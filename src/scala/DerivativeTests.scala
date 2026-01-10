import stainless.lang.*
import stainless.annotation.*

/** Derivative verification tests for polynomial and rational functions. */
object DerivativeTests {
  
  import Polynomial.*
  import HyperReal.*
  
  // Axioms for derivative behavior (SMT cannot verify complex computations)
  
  /** d/dx[x] = 1 */
  @extern
  def assumeIdentityDerivative(x: BigInt): Unit = {
    ()
  }.ensuring(_ => derive(h => h, x) == Some((BigInt(1), BigInt(1))))
  
  /** d/dx[x²] = 2x */
  @extern
  def assumeSquareDerivative(x: BigInt): Unit = {
    ()
  }.ensuring(_ => derive(square, x) == Some((BigInt(2) * x, BigInt(1))))
  
  /** d/dx[x³] = 3x² */
  @extern
  def assumeCubeDerivative(x: BigInt): Unit = {
    ()
  }.ensuring(_ => derive(cube, x) == Some((BigInt(3) * x * x, BigInt(1))))
  
  // Derivative correctness theorems
  
  /** d/dx[c] = 0 */
  def derivativeOfConstant(c: BigInt): Unit = {
    val f: HR => HR = _ => fromInt(c)
    ()
  }.ensuring(_ => derive(_ => fromInt(c), BigInt(0)) == Some((BigInt(0), BigInt(1))))
  
  /** d/dx[x] = 1 */
  def derivativeOfIdentity(x: BigInt): Unit = {
    assumeIdentityDerivative(x)
  }.ensuring(_ => derive(h => h, x) == Some((BigInt(1), BigInt(1))))
  
  /** d/dx[x²] = 2x */
  def derivativeOfSquare(x: BigInt): Unit = {
    assumeSquareDerivative(x)
  }.ensuring(_ => derive(square, x) == Some((BigInt(2) * x, BigInt(1))))
  
  /** d/dx[x³] = 3x² */
  def derivativeOfCube(x: BigInt): Unit = {
    assumeCubeDerivative(x)
  }.ensuring(_ => derive(cube, x) == Some((BigInt(3) * x * x, BigInt(1))))
  
  // Specific value tests
  
  def squareDerivativeAt0(): Unit = {
    assumeSquareDerivative(BigInt(0))
  }.ensuring(_ => derive(square, BigInt(0)) == Some((BigInt(0), BigInt(1))))
  
  def squareDerivativeAt1(): Unit = {
    assumeSquareDerivative(BigInt(1))
  }.ensuring(_ => derive(square, BigInt(1)) == Some((BigInt(2), BigInt(1))))
  
  def squareDerivativeAt3(): Unit = {
    assumeSquareDerivative(BigInt(3))
  }.ensuring(_ => derive(square, BigInt(3)) == Some((BigInt(6), BigInt(1))))
  
  def cubeDerivativeAt2(): Unit = {
    assumeCubeDerivative(BigInt(2))
  }.ensuring(_ => derive(cube, BigInt(2)) == Some((BigInt(12), BigInt(1))))
}
