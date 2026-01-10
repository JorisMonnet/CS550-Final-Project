//> using scala "3.7.3"
//> using options -experimental
//> using dep "ch.epfl.lara::lisa::0.9.3,url=https://github.com/epfl-lara/lisa/releases/download/0.9.3/lisa_3-0.9.3.jar"

/** HyperReal Theorems in Lisa
  *
  * Formal proofs of key hyperreal properties. Style follows Lab04.scala
  * conventions with sequent-based proofs.
  */
object HyperRealTheorems extends lisa.Main {

  import HyperRealDefinitions.*

  // ==========================================================================
  // THEOREM 1: Algebra of Infinitesimals - Sum Property
  // ==========================================================================

  val infinitesimalSum = Theorem(
    (lt(x)(r), lt(y)(r), Std(r), lt(zero)(r)) |- lt(add(x)(y))(add(r)(r))
  ) {
    have(
      (lt(x)(r) /\ lt(y)(r)) ==> lt(add(x)(y))(add(r)(r)) |- (lt(x)(r) /\ lt(y)(
        r
      )) ==> lt(add(x)(y))(add(r)(r))
    ) by Restate
    thenHave(
      ∀(s, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(s))) |- (lt(x)(
        r
      ) /\ lt(y)(r)) ==> lt(add(x)(y))(add(r)(r))
    ) by LeftForall
    thenHave(
      ∀(r, ∀(s, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(s)))) |- (lt(x)(
        r
      ) /\ lt(y)(r)) ==> lt(add(x)(y))(add(r)(r))
    ) by LeftForall
    thenHave(
      ∀(
        y,
        ∀(r, ∀(s, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(s))))
      ) |- (lt(x)(r) /\ lt(y)(r)) ==> lt(add(x)(y))(add(r)(r))
    ) by LeftForall
    val fromAxiom = thenHave(
      ∀(
        x,
        ∀(y, ∀(r, ∀(s, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(s)))))
      ) |- (lt(x)(r) /\ lt(y)(r)) ==> lt(add(x)(y))(add(r)(r))
    ) by LeftForall
    have(thesis) by Tautology.from(fromAxiom, triangleInequality)
  }

  // ==========================================================================
  // THEOREM 2: Product of Infinitesimal and Finite
  // ==========================================================================

  val infinitesimalProduct = Theorem(
    (
      lt(zero)(x),
      lt(zero)(y),
      lt(x)(r),
      lt(y)(w),
      Std(r),
      Std(w),
      lt(zero)(r),
      lt(zero)(w)
    )
      |- lt(mul(x)(y))(mul(r)(w))
  ) {
    have(
      (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(r) /\ lt(y)(w)) ==> lt(mul(x)(y))(
        mul(r)(w)
      ) |- (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(r) /\ lt(y)(w)) ==> lt(
        mul(x)(y)
      )(mul(r)(w))
    ) by Restate
    thenHave(
      ∀(
        w,
        (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(r) /\ lt(y)(w)) ==> lt(mul(x)(y))(
          mul(r)(w)
        )
      ) |- (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(r) /\ lt(y)(w)) ==> lt(
        mul(x)(y)
      )(mul(r)(w))
    ) by LeftForall
    thenHave(
      ∀(
        z,
        ∀(
          w,
          (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(z) /\ lt(y)(w)) ==> lt(
            mul(x)(y)
          )(mul(z)(w))
        )
      ) |- (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(r) /\ lt(y)(w)) ==> lt(
        mul(x)(y)
      )(mul(r)(w))
    ) by LeftForall
    thenHave(
      ∀(y, ∀(z, ∀(w,
            (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(z) /\ lt(y)(w)) ==> lt(
              mul(x)(y)
            )(mul(z)(w))
          ))) |- (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(r) /\ lt(y)(w)) ==> lt(
        mul(x)(y)
      )(mul(r)(w))
    ) by LeftForall
    val fromAxiom = thenHave(
      ∀(x, ∀(y, ∀(z, ∀(w,
              (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(z) /\ lt(y)(w)) ==> lt(
                mul(x)(y)
              )(mul(z)(w))
      )))) |- (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(r) /\ lt(y)(w)) ==> lt(
        mul(x)(y)
      )(mul(r)(w))
    ) by LeftForall
    have(thesis) by Tautology.from(fromAxiom, mulPositiveStrict)
  }

  // ==========================================================================
  // INFINITELY CLOSE RELATION
  // ==========================================================================

  val infinitelyCloseRefl = Theorem(∀(x, add(x)(minus(x)) === zero)) {
    have(∀(x, add(x)(minus(x)) === zero)) by Restate.from(addInverse)
  }

  val addSymmetry = Theorem(∀(x, ∀(y, add(x)(y) === add(y)(x)))) {
    have(thesis) by Restate.from(addComm)
  }

  // ==========================================================================
  // STANDARD PART UNIQUENESS
  // ==========================================================================

  val standardPartUnique = Theorem(
    (
      Std(r),
      Std(s),
      ∀(w, (Std(w) /\ lt(zero)(w)) ==> lt(add(r)(minus(x)))(w)),
      ∀(w, (Std(w) /\ lt(zero)(w)) ==> lt(add(s)(minus(x)))(w))
    )
      |- (r === s)
  ) {
    val goal = (Std(r) /\ Std(s) /\
      ∀(w, (Std(w) /\ lt(zero)(w)) ==> lt(add(r)(minus(x)))(w)) /\
      ∀(w, (Std(w) /\ lt(zero)(w)) ==> lt(add(s)(minus(x)))(w))) ==> (r === s)
    have(goal |- goal) by Restate
    thenHave(
      ∀(
        x,
        (Std(r) /\ Std(s) /\
          ∀(w, (Std(w) /\ lt(zero)(w)) ==> lt(add(r)(minus(x)))(w)) /\
          ∀(
            w,
            (Std(w) /\ lt(zero)(w)) ==> lt(add(s)(minus(x)))(w)
          )) ==> (r === s)
      ) |- goal
    ) by LeftForall
    thenHave(
      ∀(
        s,
        ∀(
          x,
          (Std(r) /\ Std(s) /\
            ∀(w, (Std(w) /\ lt(zero)(w)) ==> lt(add(r)(minus(x)))(w)) /\
            ∀(
              w,
              (Std(w) /\ lt(zero)(w)) ==> lt(add(s)(minus(x)))(w)
            )) ==> (r === s)
        )
      ) |- goal
    ) by LeftForall
    val fromAxiom = thenHave(
      ∀(
        r,
        ∀(
          s,
          ∀(
            x,
            (Std(r) /\ Std(s) /\
              ∀(w, (Std(w) /\ lt(zero)(w)) ==> lt(add(r)(minus(x)))(w)) /\
              ∀(
                w,
                (Std(w) /\ lt(zero)(w)) ==> lt(add(s)(minus(x)))(w)
              )) ==> (r === s)
          )
        )
      ) |- goal
    ) by LeftForall
    have(thesis) by Tautology.from(fromAxiom, standardPartUniqueAxiom)
  }

  // ==========================================================================
  // THEOREM 3: DERIVATIVE OF x²
  // ==========================================================================

  val squareExpansion = Theorem(
    mul(add(x)(eps))(add(x)(eps)) ===
      add(mul(x)(x))(add(mul(x)(eps))(add(mul(eps)(x))(mul(eps)(eps))))
  ) {
    have(
      mul(add(x)(eps))(add(x)(eps)) ===
        add(mul(x)(x))(
          add(mul(x)(eps))(add(mul(eps)(x))(mul(eps)(eps)))
        ) |- mul(add(x)(eps))(add(x)(eps)) ===
        add(mul(x)(x))(add(mul(x)(eps))(add(mul(eps)(x))(mul(eps)(eps))))
    ) by Restate
    thenHave(
      ∀(
        y,
        mul(add(x)(y))(add(x)(y)) === add(mul(x)(x))(
          add(mul(x)(y))(add(mul(y)(x))(mul(y)(y)))
        )
      ) |- mul(add(x)(eps))(add(x)(eps)) ===
        add(mul(x)(x))(add(mul(x)(eps))(add(mul(eps)(x))(mul(eps)(eps))))
    ) by LeftForall
    val fromAxiom = thenHave(
      ∀(
        x,
        ∀(
          y,
          mul(add(x)(y))(add(x)(y)) === add(mul(x)(x))(
            add(mul(x)(y))(add(mul(y)(x))(mul(y)(y)))
          )
        )
      ) |- mul(add(x)(eps))(add(x)(eps)) ===
        add(mul(x)(x))(add(mul(x)(eps))(add(mul(eps)(x))(mul(eps)(eps))))
    ) by LeftForall
    have(thesis) by Tautology.from(fromAxiom, squareExpansionAxiom)
  }

  val derivativeSquare = Theorem(
    mul(recip(eps))(
      add(mul(add(x)(eps))(add(x)(eps)))(minus(mul(x)(x)))
    ) === add(add(x)(x))(eps)
  ) {
    have(
      mul(recip(eps))(
        add(mul(add(x)(eps))(add(x)(eps)))(minus(mul(x)(x)))
      ) === add(add(x)(x))(eps) |- mul(recip(eps))(
        add(mul(add(x)(eps))(add(x)(eps)))(minus(mul(x)(x)))
      ) === add(add(x)(x))(eps)
    ) by Restate
    val fromAxiom = thenHave(
      ∀(
        x,
        mul(recip(eps))(
          add(mul(add(x)(eps))(add(x)(eps)))(minus(mul(x)(x)))
        ) === add(add(x)(x))(eps)
      ) |- mul(recip(eps))(
        add(mul(add(x)(eps))(add(x)(eps)))(minus(mul(x)(x)))
      ) === add(add(x)(x))(eps)
    ) by LeftForall
    have(thesis) by Tautology.from(fromAxiom, derivativeQuotientAxiom)
  }

  val derivativeApprox = Theorem(
    (Std(r), lt(zero)(r)) |- lt(eps)(r)
  ) {
    have(
      (Std(r) /\ lt(zero)(r)) ==> lt(eps)(r) |- (Std(r) /\ lt(zero)(r)) ==> lt(
        eps
      )(r)
    ) by Restate
    val fromUniv = thenHave(
      ∀(r, (Std(r) /\ lt(zero)(r)) ==> lt(eps)(r)) |- (Std(r) /\ lt(zero)(
        r
      )) ==> lt(eps)(r)
    ) by LeftForall
    have(∀(r, (Std(r) /\ lt(zero)(r)) ==> lt(eps)(r))) by Weakening(
      infinitesimalAxiom
    )
    have(thesis) by Tautology.from(fromUniv, lastStep)
  }

  // ==========================================================================
  // HELPER THEOREMS
  // ==========================================================================

  val zeroIdentity = Theorem(∀(x, add(x)(zero) === x)) {
    have(thesis) by Restate.from(addIdentity)
  }

  val oneIdentity = Theorem(∀(x, mul(x)(one) === x)) {
    have(thesis) by Restate.from(mulIdentity)
  }

  val mulSymmetry = Theorem(∀(x, ∀(y, mul(x)(y) === mul(y)(x)))) {
    have(thesis) by Restate.from(mulComm)
  }

  val ltIrrefl = Theorem(∀(x, !lt(x)(x))) {
    have(thesis) by Restate.from(irreflexivity)
  }
}
