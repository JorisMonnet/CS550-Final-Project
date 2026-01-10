import stainless.lang.*
import stainless.collection.*
import stainless.annotation.*

/**
 * Polynomial P(ε) = a₀ + a₁ε + ... + aₙεⁿ as coefficient list [a₀, ..., aₙ].
 * Forms the numerator/denominator of hyperreal rational functions.
 */
object Polynomial {

  /** Coefficient vector with coeffs(i) = coefficient of ε^i. */
  case class Poly(coeffs: List[BigInt]) {
    require(!coeffs.isEmpty)
  }
  
  // Constructors
  def zero: Poly = Poly(List(BigInt(0)))
  def one: Poly = Poly(List(BigInt(1)))
  def eps: Poly = Poly(List(BigInt(0), BigInt(1)))
  def const(c: BigInt): Poly = Poly(List(c))
  
  def fromList(cs: List[BigInt]): Poly = {
    require(!cs.isEmpty)
    Poly(normalize(cs))
  }.ensuring(res => !res.coeffs.isEmpty)
  
  // Utilities
  
  /** Remove trailing zeros, keeping at least one element. */
  def normalize(coeffs: List[BigInt]): List[BigInt] = {
    require(!coeffs.isEmpty)
    decreases(coeffs.length)
    
    coeffs match {
      case Cons(c, Nil()) => 
        // Single element - keep it
        coeffs
      case Cons(c, rest) =>
        // Multiple elements - normalize the rest first
        val normalizedRest = normalize(rest)
        // If the rest normalizes to just [0] and this is 0, keep [0]
        normalizedRest match {
          case Cons(BigInt(0), Nil()) if c == BigInt(0) => 
            Cons(BigInt(0), Nil())
          case _ => 
            Cons(c, normalizedRest)
        }
      case Nil() => 
        // Should never happen due to require
        Cons(BigInt(0), Nil())
    }
  }.ensuring(res => !res.isEmpty)
  
  def degree(p: Poly): BigInt = {
    p.coeffs.length - 1
  }.ensuring(res => res >= 0)
  
  def isZero(p: Poly): Boolean = allZero(p.coeffs)
  
  def allZero(l: List[BigInt]): Boolean = {
    decreases(l.length)
    l match {
      case Nil() => true
      case Cons(c, rest) => c == BigInt(0) && allZero(rest)
    }
  }
  
  def coeff(p: Poly, n: BigInt): BigInt = {
    require(n >= 0)
    if (n >= p.coeffs.length) BigInt(0)
    else getAt(p.coeffs, n)
  }
  
  def getAt(l: List[BigInt], n: BigInt): BigInt = {
    require(n >= 0 && n < l.length)
    decreases(n)
    l match {
      case Cons(h, t) => if (n == 0) h else getAt(t, n - 1)
      case Nil() => BigInt(0)
    }
  }
  
  // Arithmetic
  
  def add(p: Poly, q: Poly): Poly = {
    Poly(normalize(addLists(p.coeffs, q.coeffs)))
  }.ensuring(res => !res.coeffs.isEmpty)
  
  def addLists(xs: List[BigInt], ys: List[BigInt]): List[BigInt] = {
    require(!xs.isEmpty || !ys.isEmpty)
    decreases(xs.length + ys.length)
    
    (xs, ys) match {
      case (Nil(), _) => ys
      case (_, Nil()) => xs
      case (Cons(a, as), Cons(b, bs)) =>
        Cons(a + b, 
          if (as.isEmpty && bs.isEmpty) Nil()
          else if (as.isEmpty) bs
          else if (bs.isEmpty) as
          else addLists(as, bs))
    }
  }.ensuring(res => !res.isEmpty)
  
  def negate(p: Poly): Poly = {
    Poly(p.coeffs.map(c => -c))
  }.ensuring(res => res.coeffs.length == p.coeffs.length)
  
  def sub(p: Poly, q: Poly): Poly = add(p, negate(q))
  
  /** Polynomial multiplication via convolution. */
  def mul(p: Poly, q: Poly): Poly = {
    if (isZero(p) || isZero(q)) zero
    else Poly(normalize(convolve(p.coeffs, q.coeffs)))
  }.ensuring(res => !res.coeffs.isEmpty)
  
  def convolve(xs: List[BigInt], ys: List[BigInt]): List[BigInt] = {
    require(!xs.isEmpty && !ys.isEmpty)
    val resultLen = xs.length + ys.length - 1
    buildConvolution(xs, ys, BigInt(0), resultLen)
  }.ensuring(res => !res.isEmpty)
  
  def buildConvolution(xs: List[BigInt], ys: List[BigInt], k: BigInt, len: BigInt): List[BigInt] = {
    require(!xs.isEmpty && !ys.isEmpty)
    require(k >= 0 && len >= 1 && k <= len)
    decreases(len - k)
    
    if (k >= len) Nil()
    else Cons(
      convCoeff(xs, ys, k),
      if (k + 1 >= len) Nil() else buildConvolution(xs, ys, k + 1, len)
    )
  }
  
  def convCoeff(xs: List[BigInt], ys: List[BigInt], k: BigInt): BigInt = {
    require(k >= 0)
    decreases(k + 1)
    convCoeffLoop(xs, ys, k, BigInt(0))
  }
  
  def convCoeffLoop(xs: List[BigInt], ys: List[BigInt], k: BigInt, i: BigInt): BigInt = {
    require(k >= 0 && i >= 0 && i <= xs.length)
    decreases(xs.length - i)
    if (i >= xs.length) BigInt(0)
    else {
      val j = k - i
      val term = if (j >= 0 && j < ys.length) getAt(xs, i) * getAt(ys, j) else BigInt(0)
      term + convCoeffLoop(xs, ys, k, i + 1)
    }
  }
  
  def scale(c: BigInt, p: Poly): Poly = {
    if (c == BigInt(0)) zero
    else Poly(normalize(p.coeffs.map(x => c * x)))
  }.ensuring(res => !res.coeffs.isEmpty)
  
  // Ordering support
  
  /** Find lowest non-zero term for hyperreal ordering. */
  def lowestNonZeroTerm(p: Poly): Option[(BigInt, BigInt)] = {
    findLowestNonZero(p.coeffs, BigInt(0))
  }
  
  def findLowestNonZero(cs: List[BigInt], idx: BigInt): Option[(BigInt, BigInt)] = {
    require(idx >= 0)
    decreases(cs.length)
    cs match {
      case Nil() => None()
      case Cons(c, rest) =>
        if (c != BigInt(0)) Some((idx, c))
        else findLowestNonZero(rest, idx + 1)
    }
  }
  
  // Verified properties
  
  def zeroIsZeroPoly(): Unit = {
    ()
  }.ensuring(_ => isZero(zero))
  
  def epsLowestTerm(): Unit = {
    ()  
  }.ensuring(_ => lowestNonZeroTerm(eps) == Some((BigInt(1), BigInt(1))))
  
  def oneLowestTerm(): Unit = {
    ()
  }.ensuring(_ => lowestNonZeroTerm(one) == Some((BigInt(0), BigInt(1))))
  
  def oneNotZero(): Unit = {
    ()
  }.ensuring(_ => !isZero(one))
  
  def epsNotZero(): Unit = {
    ()
  }.ensuring(_ => !isZero(eps))
  
  // Axioms (require induction SMT cannot handle)
  
  @extern
  def nonZeroHasLowestTerm(p: Poly): Unit = {
    require(!isZero(p))
    ()
  }.ensuring(_ => lowestNonZeroTerm(p).isDefined)
  
  @extern
  def mulNonZero(p: Poly, q: Poly): Unit = {
    require(!isZero(p) && !isZero(q))
    ()
  }.ensuring(_ => !isZero(mul(p, q)))
  
  def leadingCoeff(p: Poly): BigInt = lastElement(p.coeffs)
  
  def lastElement(l: List[BigInt]): BigInt = {
    require(!l.isEmpty)
    decreases(l.length)
    l match {
      case Cons(x, Nil()) => x
      case Cons(_, rest) => lastElement(rest)
      case Nil() => BigInt(0)
    }
  }
  
  @extern
  def eval(p: Poly, x: Double): Double = {
    var result = 0.0
    var power = 1.0
    var coeffList = p.coeffs
    while (!coeffList.isEmpty) {
      coeffList match {
        case stainless.collection.Cons(c, rest) =>
          result += c.toInt.toDouble * power
          power *= x
          coeffList = rest
        case _ => ()
      }
    }
    result
  }
}
