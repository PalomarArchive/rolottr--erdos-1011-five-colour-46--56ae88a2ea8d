module

public import Solution

/-!
Out-of-band statement check: confirms in the Lean kernel that the five public theorems declared in
`Solution.lean` are theorems whose types are definitionally equal to the statements written out
below, independently of `Solution.lean` and of `Challenge.lean`. The check is made by declarations
the kernel has to accept (not by reading `#print axioms` output or by a meta-level `isDefEq`), and
`#print axioms` lists the axioms each theorem depends on. Run with
`lake env lean tools/lean/CheckStatement.lean` after `lake build Solution`.

The `@` on each theorem keeps its implicit arguments explicit: against an expected type that is a
definition, Lean would otherwise instantiate a leading implicit binder eagerly and then fail.
-/

/-- **Cross-edge surplus**: for a triangle-free `G` and vertex sets `P`, `Q`, `R` with `R.card ≥ 8`,
where every independent subset of `R` hits `P` and hits `Q`, and `R` is not the union of two
independent sets, the number of edges with an endpoint outside `R` is at most
`P.card * Q.card + R.card * (R.card - 4) - 1`. -/
private def expectedSurplus : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (P Q R : Finset V),
    G.CliqueFree 3 → Five.NoTwo G R → Five.Exp G R P → Five.Exp G R Q → 8 ≤ R.card →
    Five.Cost G P Q R ≤ P.card * Q.card + (R.card * (R.card - 4) - 1)

/-- **Small sides at order 46**: a triangle-free graph on `Fin 46` with chromatic number at least
`5` and no independent set of `20` vertices has at most `405` edges. -/
private def expectedSmallSides : Prop :=
  ∀ (G : SimpleGraph (Fin 46)), G.CliqueFree 3 → 5 ≤ G.chromaticNumber →
    (∀ A : Finset (Fin 46), Five.Ind G A → A.card ≤ 19) → G.edgeSet.ncard ≤ 405

/-- **Descent**: if `426` is a five-colour triangle threshold at order `47`, then `406` is one at
order `46`. -/
private def expectedDescend : Prop :=
  426 ∈ Erdos1011.thresholds 5 47 → 406 ∈ Erdos1011.thresholds 5 46

/-- **Lower bound at order 46**: every five-colour triangle threshold at order `46` is at least
`406`. -/
private def expectedLower : Prop :=
  ∀ (m : ℕ), m ∈ Erdos1011.thresholds 5 46 → 406 ≤ m

/-- **Exact threshold at order 46**: given `426 ∈ Erdos1011.thresholds 5 47`, `406` is the least
five-colour triangle threshold at order `46`. -/
private def expectedExact46 : Prop :=
  426 ∈ Erdos1011.thresholds 5 47 → IsLeast (Erdos1011.thresholds 5 46) 406

-- Direct kernel checks: the stored kernel type of each public theorem is definitionally equal to
-- the expected statement.
private example : expectedSurplus := @Five.surplus
private example : expectedSmallSides := @Five.smallSides
private example : expectedDescend := @Five.descend
private example : expectedLower := @Five.Example.lower
private example : expectedExact46 := @Five.exact46

-- The axioms each theorem depends on: must be a subset of propext, Classical.choice, Quot.sound.
#print axioms Five.surplus
#print axioms Five.smallSides
#print axioms Five.descend
#print axioms Five.Example.lower
#print axioms Five.exact46
