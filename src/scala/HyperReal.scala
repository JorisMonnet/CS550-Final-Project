import stainless.lang.*
import stainless.collection.*
import stainless.annotation.*

/**
 * HyperReal numbers as rational functions H = P(ε)/Q(ε).
 * Ordered with 0 < ε < r for all real r > 0.
 */
object HyperReal {
  
  import Polynomial.*
  
  case class HR(num: Poly, den: Poly) {
    require(!isZero(den))
  }
  
  // Constructors
  def hrZero: HR = HR(Polynomial.zero, Polynomial.one)
  def hrOne: HR = HR(Polynomial.one, Polynomial.one)
  def hrEps: HR = HR(Polynomial.eps, Polynomial.one)
  def fromInt(n: BigInt): HR = HR(Polynomial.const(n), Polynomial.one)
  def withInfinitesimal(x: BigInt): HR = HR(Poly(List(x, BigInt(1))), Polynomial.one)
  
  // Arithmetic
  def hrAdd(h1: HR, h2: HR): HR = {
    Polynomial.mulNonZero(h1.den, h2.den)
    HR(add(mul(h1.num, h2.den), mul(h2.num, h1.den)), mul(h1.den, h2.den))
  }
  
  def hrNeg(h: HR): HR = HR(negate(h.num), h.den)
  def hrSub(h1: HR, h2: HR): HR = hrAdd(h1, hrNeg(h2))
  
  def hrMul(h1: HR, h2: HR): HR = {
    Polynomial.mulNonZero(h1.den, h2.den)
    HR(mul(h1.num, h2.num), mul(h1.den, h2.den))
  }
  
  def hrInv(h: HR): HR = {
    require(!isZero(h.num))
    HR(h.den, h.num)
  }
  
  def hrDiv(h1: HR, h2: HR): HR = {
    require(!isZero(h2.num))
    hrMul(h1, hrInv(h2))
  }
  
  // Ordering
  def sign(h: HR): BigInt = {
    (lowestNonZeroTerm(h.num), lowestNonZeroTerm(h.den)) match {
      case (None(), _) => BigInt(0)
      case (Some((_, a)), Some((_, b))) => 
        (if (a > 0) BigInt(1) else BigInt(-1)) * (if (b > 0) BigInt(1) else BigInt(-1))
      case _ => BigInt(0)
    }
  }
  
  def isHRZero(h: HR): Boolean = isZero(h.num)
  def isPositive(h: HR): Boolean = sign(h) == BigInt(1)
  def hrLt(h1: HR, h2: HR): Boolean = isPositive(hrSub(h2, h1))
  def hrEq(h1: HR, h2: HR): Boolean = isHRZero(hrSub(h1, h2))
  
  // Classification
  def isInfinitesimal(h: HR): Boolean = {
    (lowestNonZeroTerm(h.num), lowestNonZeroTerm(h.den)) match {
      case (None(), _) => true
      case (Some((k, _)), Some((j, _))) => k > j
      case _ => false
    }
  }
  
  def isFinite(h: HR): Boolean = {
    (lowestNonZeroTerm(h.num), lowestNonZeroTerm(h.den)) match {
      case (None(), _) => true
      case (Some((k, _)), Some((j, _))) => k >= j
      case _ => false
    }
  }
  
  def isInfinite(h: HR): Boolean = !isFinite(h)
  
  // Standard part
  def standardPart(h: HR): Option[(BigInt, BigInt)] = {
    require(isFinite(h))
    (lowestNonZeroTerm(h.num), lowestNonZeroTerm(h.den)) match {
      case (None(), _) => Some((BigInt(0), BigInt(1)))
      case (Some((k, ak)), Some((j, bj))) =>
        if (k > j) Some((BigInt(0), BigInt(1)))
        else if (k == j) Some((ak, bj))
        else None()
      case _ => None()
    }
  }
  
  def infinitelyClose(h1: HR, h2: HR): Boolean = isInfinitesimal(hrSub(h1, h2))
  
  // Differentiation via infinitesimals
  def derive(f: HR => HR, x: BigInt): Option[(BigInt, BigInt)] = {
    val xPlusEps = withInfinitesimal(x)
    val diff = hrSub(f(xPlusEps), f(fromInt(x)))
    val quotient = hrDiv(diff, hrEps)
    if (isFinite(quotient)) standardPart(quotient) else None()
  }
  
  def square(h: HR): HR = hrMul(h, h)
  def cube(h: HR): HR = hrMul(h, hrMul(h, h))
}
