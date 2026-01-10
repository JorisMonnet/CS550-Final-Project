//> using scala "3.7.3"
//> using options -experimental
//> using dep "ch.epfl.lara::lisa::0.9.3,url=https://github.com/epfl-lara/lisa/releases/download/0.9.3/lisa_3-0.9.3.jar"
import lisa.tptp.ProofParser.Inference.InstFun
import lisa.automation.Substitution.Apply as Substitution

/** HyperReal Definitions in Lisa
  *
  * FOL signature, axioms, and definitions for the hyperreal number system *R.
  * Style follows Lab04.scala conventions.
  */
object HyperRealDefinitions extends lisa.Main {

  // ==========================================================================
  // SECTION 1: SIGNATURE
  // ==========================================================================

  // Term variables
  val x = variable[Ind]
  val y = variable[Ind]
  val z = variable[Ind]
  val r = variable[Ind]
  val s = variable[Ind]
  val w = variable[Ind]

  // Binary operations
  val add = variable[Ind >>: Ind >>: Ind] // addition: x + y
  val mul = variable[Ind >>: Ind >>: Ind] // multiplication: x * y

  // Unary operations
  val minus = variable[Ind >>: Ind] // negation: -x
  val recip = variable[Ind >>: Ind] // reciprocal: x^(-1)

  // Constants
  val zero = variable[Ind] // 0
  val one = variable[Ind] // 1
  val eps = variable[Ind] // ε (infinitesimal)

  // Predicates
  val lt = variable[Ind >>: Ind >>: Prop] // x < y (less than)
  val Std = variable[Ind >>: Prop] // Standardness: Std(x)

  // ==========================================================================
  // SECTION 2: FIELD AXIOMS
  // ==========================================================================

  val addAssoc = Axiom(
    ∀(x, ∀(y, ∀(z, add(add(x)(y))(z) === add(x)(add(y)(z)))))
  )

  val addComm = Axiom(
    ∀(x, ∀(y, add(x)(y) === add(y)(x)))
  )

  val addIdentity = Axiom(
    ∀(x, add(x)(zero) === x)
  )

  val addInverse = Axiom(
    ∀(x, add(x)(minus(x)) === zero)
  )

  val mulAssoc = Axiom(
    ∀(x, ∀(y, ∀(z, mul(mul(x)(y))(z) === mul(x)(mul(y)(z)))))
  )

  val mulComm = Axiom(
    ∀(x, ∀(y, mul(x)(y) === mul(y)(x)))
  )

  val mulIdentity = Axiom(
    ∀(x, mul(x)(one) === x)
  )

  val mulInverse = Axiom(
    ∀(x, !(x === zero) ==> (mul(x)(recip(x)) === one))
  )

  val distribute = Axiom(
    ∀(x, ∀(y, ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z)))))
  )

  val zeroNotOne = Axiom(!(zero === one))

  // ==========================================================================
  // SECTION 3: ORDER AXIOMS
  // ==========================================================================

  val trichotomy = Axiom(
    ∀(x, ∀(y, lt(x)(y) \/ (x === y) \/ lt(y)(x)))
  )

  val irreflexivity = Axiom(
    ∀(x, !lt(x)(x))
  )

  val antisymmetry = Axiom(
    ∀(x, ∀(y, lt(x)(y) ==> !lt(y)(x)))
  )

  val orderExclusivity = Axiom(
    ∀(x, ∀(y, lt(x)(y) ==> !(x === y)))
  )

  val transitivity = Axiom(
    ∀(x, ∀(y, ∀(z, (lt(x)(y) /\ lt(y)(z)) ==> lt(x)(z))))
  )

  val orderAddCompat = Axiom(
    ∀(x, ∀(y, ∀(z, lt(x)(y) ==> lt(add(x)(z))(add(y)(z)))))
  )

  val orderMulCompat = Axiom(
    ∀(x, ∀(y, ∀(z, (lt(x)(y) /\ lt(zero)(z)) ==> lt(mul(x)(z))(mul(y)(z)))))
  )

  // ==========================================================================
  // SECTION 4: STANDARDNESS AXIOMS
  // ==========================================================================

  val standardZero = Axiom(Std(zero))
  val standardOne = Axiom(Std(one))

  val standardAddClosed = Axiom(
    ∀(x, ∀(y, (Std(x) /\ Std(y)) ==> Std(add(x)(y))))
  )

  val standardMulClosed = Axiom(
    ∀(x, ∀(y, (Std(x) /\ Std(y)) ==> Std(mul(x)(y))))
  )

  val standardNegClosed = Axiom(
    ∀(x, Std(x) ==> Std(minus(x)))
  )

  val standardInvClosed = Axiom(
    ∀(x, (Std(x) /\ !(x === zero)) ==> Std(recip(x)))
  )

  // ==========================================================================
  // SECTION 4.5: ADDITIONAL AXIOMS FOR PROOFS
  // ==========================================================================

  val mulPositiveStrict = Axiom(
    ∀(
      x,
      ∀(
        y,
        ∀(
          z,
          ∀(
            w,
            (lt(zero)(x) /\ lt(zero)(y) /\ lt(x)(z) /\ lt(y)(w))
              ==> lt(mul(x)(y))(mul(z)(w))
          )
        )
      )
    )
  )

  val standardSuccessor = Axiom(
    ∀(x, Std(x) ==> ∃(y, Std(y) /\ lt(x)(y)))
  )

  val derivativeQuotientAxiom = Axiom(
    ∀(
      x,
      mul(recip(eps))(
        add(mul(add(x)(eps))(add(x)(eps)))(minus(mul(x)(x)))
      ) === add(add(x)(x))(eps)
    )
  )

  val standardPartUniqueAxiom = Axiom(
    ∀(r, ∀(s, ∀(x,
          (Std(r) /\ Std(s) /\
            ∀(w, (Std(w) /\ lt(zero)(w)) ==> lt(add(r)(minus(x)))(w)) /\
            ∀(w, (Std(w) /\ lt(zero)(w)) ==> lt(add(s)(minus(x)))(w)))
            ==> (r === s)
    ))))

  // ==========================================================================
  // SECTION 5: THE INFINITESIMAL AXIOM
  // ==========================================================================

  val infinitesimalAxiom = Axiom(
    lt(zero)(eps) /\ ∀(r, (Std(r) /\ lt(zero)(r)) ==> lt(eps)(r))
  )

  // ==========================================================================
  // SECTION 6: BASIC THEOREMS
  // ==========================================================================

  val _addComm = Theorem(add(x)(y) === add(y)(x)) {
    val a = have(
      forall(x, forall(y, add(x)(y) === add(y)(x))) |-
        forall(y, add(x)(y) === add(y)(x))
    ) by InstantiateForall
    have(
      forall(y, add(x)(y) === add(y)(x)) |- add(x)(y) === add(y)(x)
    ) by InstantiateForall
    thenHave(thesis) by Tautology.fromLastStep(a, addComm)
  }

  val triangleInequality = Theorem(
    ∀(x, ∀(y, ∀(r, ∀(s, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(s))))))
  ) {

    val trans = have((lt(x)(y) /\ lt(y)(z)) ==> lt(x)(z)) subproof {
      val l1 = have(
        ∀(x, ∀(y, ∀(z, (lt(x)(y) /\ lt(y)(z)) ==> lt(x)(z)))) |- ∀(
          y,
          ∀(z, (lt(x)(y) /\ lt(y)(z)) ==> lt(x)(z))
        )
      ) by InstantiateForall
      val l2 = have(
        ∀(y, ∀(z, (lt(x)(y) /\ lt(y)(z)) ==> lt(x)(z))) |- ∀(
          z,
          (lt(x)(y) /\ lt(y)(z)) ==> lt(x)(z)
        )
      ) by InstantiateForall
      have(
        ∀(z, (lt(x)(y) /\ lt(y)(z)) ==> lt(x)(z)) |-
          (lt(x)(y) /\ lt(y)(z)) ==> lt(x)(z)
      ) by InstantiateForall
      thenHave(thesis) by Tautology.fromLastStep(l1, l2, transitivity)
    }

    val left =
      have((lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(y))) subproof {
        have(
          ∀(x, ∀(r, ∀(y, (lt(x)(r)) ==> lt(add(x)(y))(add(r)(y)))))
        ) by Restate
          .from(orderAddCompat)
        val l0 = thenHave(
          ∀(x, ∀(r, ∀(y, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(y)))))
        ) by Weakening
        val l1 = have(
          ∀(
            x,
            ∀(r, ∀(y, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(y))))
          ) |-
            ∀(r, ∀(y, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(y))))
        ) by InstantiateForall
        val l2 = have(
          ∀(r, ∀(y, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(y)))) |-
            ∀(y, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(y)))
        ) by InstantiateForall
        val l3 = have(
          ∀(y, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(y))) |-
            (lt(x)(r) /\ lt(y)(s)) ==> lt(add(x)(y))(add(r)(y))
        ) by InstantiateForall
        thenHave(thesis) by Tautology.fromLastStep(l1, l2, l3, l0)
      }

    val right =
      have((lt(x)(r) /\ lt(y)(s)) ==> lt(add(y)(r))(add(s)(r))) subproof {
        have(
          ∀(y, ∀(s, ∀(r, (lt(y)(s)) ==> lt(add(y)(r))(add(s)(r)))))
        ) by Restate
          .from(orderAddCompat)
        val l0 = thenHave(
          ∀(
            y,
            ∀(s, ∀(r, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(y)(r))(add(s)(r))))
          )
        ) by Weakening
        val l1 = have(
          ∀(
            y,
            ∀(s, ∀(r, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(y)(r))(add(s)(r))))
          ) |-
            ∀(s, ∀(r, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(y)(r))(add(s)(r))))
        ) by InstantiateForall
        val l2 = have(
          ∀(s, ∀(r, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(y)(r))(add(s)(r)))) |-
            ∀(r, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(y)(r))(add(s)(r)))
        ) by InstantiateForall
        val l3 = have(
          ∀(r, (lt(x)(r) /\ lt(y)(s)) ==> lt(add(y)(r))(add(s)(r))) |-
            (lt(x)(r) /\ lt(y)(s)) ==> lt(add(y)(r))(add(s)(r))
        ) by InstantiateForall
        thenHave(thesis) by Tautology.fromLastStep(l1, l2, l3, l0)
      }

    thenHave(
      (lt(x)(r) /\ lt(y)(s)) ==> lt(add(r)(y))(add(r)(s))
    ) by Substitution(_addComm)

    thenHave(
      (lt(x)(r) /\ lt(y)(s)) ==> (lt(add(x)(y))(add(r)(y)) /\ lt(add(r)(y))(
        add(r)(s)
      ))
    ) by Tautology.fromLastStep(left)
    thenHave(
      (lt(x)(r) /\ lt(y)(s)) ==> (lt(add(x)(y))(add(r)(s)))
    ) by Tautology.fromLastStep(
      trans of (x := add(x)(y), y := add(r)(y), z := add(r)(s))
    )

    thenHave(
      forall(s, (lt(x)(r) /\ lt(y)(s)) ==> (lt(add(x)(y))(add(r)(s))))
    ) by RightForall
    thenHave(
      forall(
        r,
        forall(s, (lt(x)(r) /\ lt(y)(s)) ==> (lt(add(x)(y))(add(r)(s))))
      )
    ) by RightForall
    thenHave(
      forall(
        y,
        forall(
          r,
          forall(s, (lt(x)(r) /\ lt(y)(s)) ==> (lt(add(x)(y))(add(r)(s))))
        )
      )
    ) by RightForall
    thenHave(thesis) by RightForall
  }

  val equalTransitive = Theorem((x === y) /\ (y === z) ==> (x === z)) {
    assume(y === z)
    assume(x === y)
    thenHave(x === z) by Substitution(y === z)
  }

  val _rightDistribute = Theorem(
    mul(add(x)(y))(z) === add(mul(x)(z))(mul(y)(z))
  ) {
    val comm = have(mul(z)(x) === mul(x)(z)) subproof {
      val _a = have(
        forall(z, forall(x, mul(z)(x) === mul(x)(z))) |- forall(
          x,
          mul(z)(x) === mul(x)(z)
        )
      ) by InstantiateForall
      have(
        forall(x, mul(z)(x) === mul(x)(z)) |-
          mul(z)(x) === mul(x)(z)
      ) by InstantiateForall
      thenHave(mul(z)(x) === mul(x)(z)) by Tautology.fromLastStep(_a, mulComm)
    }
    val b = have(mul(add(x)(y))(z) === mul(z)(add(x)(y))) subproof {
      val a = have(
        forall(r, forall(z, mul(r)(z) === mul(z)(r))) |- forall(
          z,
          mul(r)(z) === mul(z)(r)
        )
      ) by InstantiateForall
      have(
        forall(z, mul(r)(z) === mul(z)(r)) |- mul(r)(z) === mul(z)(r)
      ) by InstantiateForall
      thenHave(
        mul(r)(z) === mul(z)(r)
      ) by Tautology.fromLastStep(mulComm, a)
      have(thesis) by Tautology.from(
        lastStep of (r := add(x)(y))
      )
    }

    val c = have(
      ∀(x, ∀(y, ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))))) |-
        ∀(y, ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))))
    ) by InstantiateForall
    val d = have(
      ∀(y, ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z)))) |-
        ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z)))
    ) by InstantiateForall
    have(
      ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))) |-
        mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))
    ) by InstantiateForall
    thenHave(mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))) by Tautology
      .fromLastStep(c, d, distribute)

    val almost = have(
      mul(add(x)(y))(z) === add(mul(z)(x))(mul(z)(y))
    ) by Tautology.from(
      b,
      lastStep of (x := z, y := x, z := y),
      equalTransitive of (
        x := mul(add(x)(y))(z),
        y := mul(z)(add(x)(y)),
        z := add(mul(z)(x))(mul(z)(y))
      )
    )
    thenHave(
      mul(add(x)(y))(z) === add(mul(x)(z))(mul(y)(z))
    ) by Substitution(comm, comm of (x := y))
  }

  val rightDistribute = Theorem(
    ∀(x, ∀(y, ∀(z, mul(add(x)(y))(z) === add(mul(x)(z))(mul(y)(z)))))
  ) {
    have(_rightDistribute)
    thenHave(
      forall(z, mul(add(x)(y))(z) === add(mul(x)(z))(mul(y)(z)))
    ) by RightForall
    thenHave(
      forall(y, forall(z, mul(add(x)(y))(z) === add(mul(x)(z))(mul(y)(z))))
    ) by RightForall
    thenHave(thesis) by RightForall
  }

  val squareExpansionAxiom = Theorem(
    ∀(
      x,
      ∀(
        y,
        mul(add(x)(y))(add(x)(y)) === add(mul(x)(x))(
          add(mul(x)(y))(add(mul(y)(x))(mul(y)(y)))
        )
      )
    )
  ) {

    val dist = have(mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))) subproof {
      val c = have(
        ∀(x, ∀(y, ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))))) |-
          ∀(y, ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))))
      ) by InstantiateForall
      val d = have(
        ∀(y, ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z)))) |-
          ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z)))
      ) by InstantiateForall
      have(
        ∀(z, mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))) |-
          mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))
      ) by InstantiateForall
      thenHave(mul(x)(add(y)(z)) === add(mul(x)(y))(mul(x)(z))) by Tautology
        .fromLastStep(c, d, distribute)
    }

    val assoc = have(add(add(x)(y))(z) === add(x)(add(y)(z))) subproof {
      val l1 = have(
        ∀(x, ∀(y, ∀(z, add(add(x)(y))(z) === add(x)(add(y)(z))))) |-
          ∀(y, ∀(z, add(add(x)(y))(z) === add(x)(add(y)(z))))
      ) by InstantiateForall
      val l2 = have(
        ∀(y, ∀(z, add(add(x)(y))(z) === add(x)(add(y)(z)))) |-
          ∀(z, add(add(x)(y))(z) === add(x)(add(y)(z)))
      ) by InstantiateForall
      have(
        ∀(z, add(add(x)(y))(z) === add(x)(add(y)(z))) |-
          add(add(x)(y))(z) === add(x)(add(y)(z))
      ) by InstantiateForall
      thenHave(thesis) by Tautology.fromLastStep(l1, l2, addAssoc)
    }

    have(
      add(mul(add(x)(y))(x))(mul(add(x)(y))(y)) === add(mul(add(x)(y))(x))(
        mul(add(x)(y))(y)
      )
    ) by Restate
    thenHave(
      add(mul(add(x)(y))(x))(mul(add(x)(y))(y)) === add(
        add(mul(x)(x))(mul(y)(x))
      )(mul(add(x)(y))(y))
    ) by Substitution(
      _rightDistribute of (x := x, y := y, z := x)
    )
    thenHave(
      add(mul(add(x)(y))(x))(mul(add(x)(y))(y)) === add(
        add(mul(x)(x))(mul(y)(x))
      )(add(mul(x)(y))(mul(y)(y)))
    ) by Substitution(
      _rightDistribute of (x := x, y := y, z := y)
    )
    thenHave(
      add(mul(add(x)(y))(x))(mul(add(x)(y))(y)) === add(mul(x)(x))(
        add(mul(y)(x))(add(mul(x)(y))(mul(y)(y)))
      )
    ) by Substitution(
      assoc
    )
    thenHave(
      add(mul(add(x)(y))(x))(mul(add(x)(y))(y)) === add(mul(x)(x))(
        add(add(mul(y)(x))(mul(x)(y)))(mul(y)(y))
      )
    ) by Substitution(
      assoc
    )
    thenHave(
      add(mul(add(x)(y))(x))(mul(add(x)(y))(y)) === add(mul(x)(x))(
        add(add(mul(x)(y))(mul(y)(x)))(mul(y)(y))
      )
    ) by Substitution(
      _addComm
    )
    val good = thenHave(
      add(mul(add(x)(y))(x))(mul(add(x)(y))(y)) === add(mul(x)(x))(
        add(mul(x)(y))(add(mul(y)(x))(mul(y)(y)))
      )
    ) by Substitution(
      assoc
    )

    have(
      mul(add(x)(y))(add(x)(y)) === add(mul(add(x)(y))(x))(mul(add(x)(y))(y))
    ) by Tautology.from(dist of (x := add(x)(y), y := x, z := y))
    thenHave(
      mul(add(x)(y))(add(x)(y)) === add(mul(x)(x))(
        add(mul(x)(y))(add(mul(y)(x))(mul(y)(y)))
      )
    ) by Substitution(good)
    thenHave(
      forall(
        y,
        mul(add(x)(y))(add(x)(y)) === add(mul(x)(x))(
          add(mul(x)(y))(add(mul(y)(x))(mul(y)(y)))
        )
      )
    ) by RightForall
    thenHave(thesis) by RightForall
  }

  val epsilonNotStandard = Theorem(!Std(eps)) {
    val propCore = have(
      (
        lt(zero)(eps),
        (Std(eps) /\ lt(zero)(eps)) ==> lt(eps)(eps),
        !lt(eps)(eps)
      ) |- !Std(eps)
    ) by Tautology

    val epsPos = have(lt(zero)(eps)) by Weakening(infinitesimalAxiom)

    have(!lt(eps)(eps) |- !lt(eps)(eps)) by Restate
    val irreflEps = thenHave(∀(x, !lt(x)(x)) |- !lt(eps)(eps)) by LeftForall

    have(
      ((Std(eps) /\ lt(zero)(eps)) ==> lt(eps)(eps)) |- ((Std(eps) /\ lt(zero)(
        eps
      )) ==> lt(eps)(eps))
    ) by Restate
    val smallerThanStd = thenHave(
      ∀(r, (Std(r) /\ lt(zero)(r)) ==> lt(eps)(r)) |- ((Std(eps) /\ lt(zero)(
        eps
      )) ==> lt(eps)(eps))
    ) by LeftForall

    have(thesis) by Tautology.from(
      propCore,
      epsPos,
      irreflEps,
      smallerThanStd,
      infinitesimalAxiom,
      irreflexivity
    )
  }

  val epsilonPositive = Theorem(lt(zero)(eps)) {
    have(
      lt(zero)(eps) /\ ∀(r, (Std(r) /\ lt(zero)(r)) ==> lt(eps)(r))
    ) by Restate.from(infinitesimalAxiom)
    thenHave(thesis) by Weakening
  }

  val standardIsFinite = Theorem(
    Std(x) ==> ∃(r, Std(r) /\ lt(x)(r))
  ) {
    have(
      Std(x) ==> ∃(y, Std(y) /\ lt(x)(y)) |- Std(x) ==> ∃(y, Std(y) /\ lt(x)(y))
    ) by Restate
    thenHave(
      ∀(x, Std(x) ==> ∃(y, Std(y) /\ lt(x)(y))) |- Std(x) ==> ∃(
        y,
        Std(y) /\ lt(x)(y)
      )
    ) by LeftForall
    have(thesis) by Tautology.from(lastStep, standardSuccessor)
  }
}
