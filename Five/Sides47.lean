module

public import Five.Structure

/-!
# Sides at order 47 (Erdős Problem #1011)

The pricing and degree-sum bounds of `Five/Structure.lean`, applied at order 47. A triangle-free
graph on `Fin 47` that needs five colours and whose maximal pair `P`, `Q` of disjoint independent
sets leaves at least eight vertices has at most `424` edges (`sides47_thm`). The proof uses
nothing from outside this repository and makes no hypothesis on the independence number: for
`R.card ≥ 11` the degree-sum inequality `square_bound` is applied to the whole graph with every
edge degree sum at most `36`, and for `R.card = 8, 9, 10` the cross-edge surplus `surplus_thm`
is combined with the degree-sum inequality inside `R`, as in `smallSides_thm` at order 46.

The bound is one short of the `425` that the order-47 threshold needs, and it says nothing about a
graph whose maximal pair leaves fewer than eight vertices. That small-residual case is where the
order-47 bound is actually needed, and it is supplied by the imported registered theorem in
`Five/Bridge.lean`.
-/

@[expose] public section

open SimpleGraph Finset

namespace Five

/-- **Sides at order 47**: a triangle-free graph on `Fin 47` with chromatic number at least `5`
whose maximal pair of disjoint independent sets leaves a residual of at least `8` vertices has
at most `424` edges. -/
theorem sides47_of_best {G : SimpleGraph (Fin 47)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber) {P Q R : Finset (Fin 47)} (h : Best G P Q R)
    (hs : 8 ≤ R.card) : G.edgeSet.ncard ≤ 424 := by
  classical
  have hsize := h.size
  rw [Fintype.card_fin] at hsize
  by_contra! hbad
  have hle : R.card ≤ 10 := by
    by_contra! hr
    have hh := square_bound (G := G) (R := univ) (m := 36) (by
      intro x _ y _ ha
      exact (h.best _ _ (nb_ind ht _ x) (nb_ind ht _ y) (nb_disj ht _ ha)).trans
        (by omega)) 17
    rw [card_univ,Fintype.card_fin,cut_univ] at hh
    omega
  have hi := h.dense ht hc hs
  have hpair (x : Fin 47) (_ : x ∈ R) (y : Fin 47) (_ : y ∈ R) (ha : G.Adj x y) :
      (nb G R x).card + (nb G R y).card ≤ R.card - 1 :=
    Nat.le_sub_one_of_lt (pair_lt ht (h.notTwo hc) ha)
  have he : 4*(P.card*Q.card) ≤ (P.card+Q.card)^2 := by
    rcases le_total P.card Q.card with h|h
    · obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]
      nlinarith
    · obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]
      nlinarith
  rcases (show R.card = 8 ∨ R.card = 9 ∨ R.card = 10 by omega) with hr|hr|hr
  · have hh := square_bound hpair 3
    rw [hr] at hh hi
    rw [show P.card+Q.card = 39 by omega] at he
    omega
  · have hh := square_bound hpair 4
    rw [hr] at hh hi
    rw [show P.card+Q.card = 38 by omega] at he
    omega
  · have hh := square_bound hpair 4
    rw [hr] at hh hi
    rw [show P.card+Q.card = 37 by omega] at he
    omega

/-- The same bound with the defining properties of the maximal pair as explicit hypotheses;
this is the statement that `Five46/Challenge.lean` repeats. -/
theorem sides47_thm {G : SimpleGraph (Fin 47)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber) {P Q R : Finset (Fin 47)} (hl : Ind G P) (hr : Ind G Q)
    (hd : Disjoint P Q) (hrest : R = univ \ (P ∪ Q))
    (hbest : ∀ X Y : Finset (Fin 47), Ind G X → Ind G Y → Disjoint X Y →
      X.card + Y.card ≤ P.card + Q.card)
    (hs : 8 ≤ R.card) : G.edgeSet.ncard ≤ 424 :=
  sides47_of_best ht hc ⟨hl, hr, hd, hrest, hbest⟩ hs

end Five

end
