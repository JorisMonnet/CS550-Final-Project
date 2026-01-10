import stainless.annotation.*

/**
 * Main Entry Point for Interactive Testing
 */
object HyperRealDemo {
  
  import Polynomial.*
  import HyperReal.*
  
  @extern
  def showDerivative(name: String, f: HR => HR, x: BigInt): Unit = {
    val result = derive(f, x)
    result match {
      case stainless.lang.Some((num, den)) =>
        println(s"d/dx[$name] at x=$x = $num/$den")
      case stainless.lang.None() =>
        println(s"d/dx[$name] at x=$x = undefined")
    }
  }
  
  @extern
  def showClassification(name: String, h: HR): Unit = {
    val cls = 
      if (isInfinitesimal(h)) "infinitesimal"
      else if (isFinite(h)) "finite"
      else "infinite"
    println(s"$name is $cls")
  }
  
  @extern
  def main(args: Array[String]): Unit = {
    println("=== HyperReal Demonstration ===\n")
    
    println("-- Classifications --")
    showClassification("0", hrZero)
    showClassification("1", hrOne)
    showClassification("ε", hrEps)
    showClassification("1/ε", hrInv(hrEps))
    
    println("\n-- Derivatives --")
    showDerivative("x²", square, BigInt(0))
    showDerivative("x²", square, BigInt(1))
    showDerivative("x²", square, BigInt(3))
    showDerivative("x³", cube, BigInt(2))
    
    println("\n-- Comparisons --")
    println(s"ε > 0: ${isPositive(hrEps)}")
    println(s"ε < 1: ${hrLt(hrEps, hrOne)}")
    
    println("\n=== Done ===")
  }
}
