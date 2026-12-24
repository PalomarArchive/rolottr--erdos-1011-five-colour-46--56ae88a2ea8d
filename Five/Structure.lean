module

public import Five.Pin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Structure (Erdős Problem #1011)

The order-46 descent and sharpness witness for the five-colour triangle threshold, over the
`Erdos1011.thresholds` definition of `Five/Pin.lean`.

Four of the compared theorems keep their public names and are declared in `Five46/Solution.lean`,
each from its backing theorem here: `Five.surplus` (`surplus_thm`), `Five.smallSides`
(`smallSides_thm`), `Five.descend` (`descend_thm`) and `Five.Example.lower`
(`Five.Example.lower_thm`). The conditional implication `Five.exact46_of_at47` is declared there
from `Five.exact46_thm` here as well. `Five46/Challenge.lean` states these theorems against Mathlib
alone, with the definitions they mention.
-/

@[expose] public section

open Finset SimpleGraph
namespace Five
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {P Q R A B X Y : Finset V}

def Ind (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ¬ G.Adj x y

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Ind.sub (h : Ind G A) (hs : B ⊆ A) : Ind G B :=
  fun _ hx _ hy => h (hs hx) (hs hy)

def nb (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V) :=
  A.filter (G.Adj x)

def cut (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  ∑ x ∈ A, (nb G B x).card

omit [DecidableEq V] in
theorem cut_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cut G A B = cut G B A := by
  simp only [cut, nb, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    simp only [G.adj_comm y x]

theorem cut_split (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (h : X ⊆ A) : cut G A B = cut G (A \ X) B + cut G X B :=
  (sum_sdiff h).symm

theorem cut_split' (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (h : X ⊆ A) : cut G B A = cut G B (A \ X) + cut G B X := by
  rw [cut_symm, cut_split G B h, cut_symm G _ B, cut_symm G X B]

omit [DecidableEq V] in
theorem cut_zero (h : Ind G A) : cut G A A = 0 := by
  apply sum_eq_zero
  intro x hx
  exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy =>
    h hx (mem_filter.mp hy).1 (mem_filter.mp hy).2)

omit [DecidableRel G.Adj] in
theorem noTri (ht : G.CliqueFree 3) {x y z : V}
    (h : G.Adj x y) (i : G.Adj x z) (j : G.Adj y z) : False :=
  ht _ (is3Clique_iff.mpr ⟨x,y,z,h,i,j,rfl⟩)

theorem nb_ind (ht : G.CliqueFree 3) (A : Finset V) (x : V) : Ind G (nb G A x) :=
  fun _ hy _ hz => noTri ht (mem_filter.mp hy).2 (mem_filter.mp hz).2

theorem nb_disj (ht : G.CliqueFree 3) (A : Finset V) {x y : V}
    (h : G.Adj x y) : Disjoint (nb G A x) (nb G A y) :=
  disjoint_left.mpr fun _ hi hj => noTri ht h (mem_filter.mp hi).2 (mem_filter.mp hj).2

noncomputable def hit (G : SimpleGraph V) (P I : Finset V) : Finset V := by
  classical
  exact P.filter fun x => ∃ y ∈ I, G.Adj x y

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem mem_hit {x : V} :
    x ∈ hit G P A ↔ x ∈ P ∧ ∃ y ∈ A, G.Adj x y := by
  classical
  simp [hit]

def Exp (G : SimpleGraph V) (R P : Finset V) :=
  ∀ I ⊆ R, Ind G I → I.card ≤ (hit G P I).card

omit [DecidableRel G.Adj] in
/-- Each row of an inclusion-minimal expansion system belongs to a tight constraint. -/
theorem thin (h : Exp G R P) :
    ∃ X ⊆ P, Exp G R X ∧ X.card ≤ R.card := by
  classical
  let F := P.powerset.filter (Exp G R)
  have hp : P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨X,hx,hmin⟩ := exists_min_image F card ⟨P,hp⟩
  obtain ⟨hxp,he⟩ := mem_filter.mp hx
  refine ⟨X,mem_powerset.mp hxp,he,?_⟩
  have tight (x : V) (hm : x ∈ X) :
      ∃ I ⊆ R, Ind G I ∧ (hit G X I).card = I.card ∧ x ∈ hit G X I := by
    have hn : ¬Exp G R (X.erase x) := by
      intro h'
      have hs := (erase_subset x X).trans (mem_powerset.mp hxp)
      exact (card_erase_lt_of_mem hm).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr hs,h'⟩))
    unfold Exp at hn
    push Not at hn
    obtain ⟨I,hi,ii,hlt⟩ := hn
    rw [show hit G (X.erase x) I = (hit G X I).erase x by ext; simp [and_assoc]] at hlt
    have hge := he I hi ii
    by_cases hm' : x ∈ hit G X I
    · rw [card_erase_of_mem hm'] at hlt
      exact ⟨I,hi,ii,by omega,hm'⟩
    · rw [erase_eq_of_notMem hm'] at hlt
      omega
  have cover (Y : Finset V) (hy : Y ⊆ X) :
      ∃ U ⊆ R, Y ⊆ hit G X U ∧ (hit G X U).card ≤ U.card := by
    induction Y using Finset.induction_on with
    | empty => exact ⟨∅,empty_subset _,empty_subset _,by simp [hit]⟩
    | @insert x Y _ ih =>
      obtain ⟨I,hi,ii,ht,hm⟩ := tight x (hy (mem_insert_self _ _))
      obtain ⟨U,hu,hc,hb⟩ := ih ((subset_insert _ _).trans hy)
      have eq : hit G X (I ∪ U) = hit G X I ∪ hit G X U := by
        ext; simp only [mem_hit,mem_union]; grind
      refine ⟨I ∪ U,union_subset hi hu,?_,?_⟩
      · rw [eq]
        exact insert_subset (mem_union_left _ hm) (hc.trans subset_union_right)
      · rw [eq]
        have hs : hit G X (I ∩ U) ⊆ hit G X I ∩ hit G X U := by
          intro z hz
          obtain ⟨hz',w,hw,ha⟩ := mem_hit.mp hz
          exact mem_inter.mpr ⟨mem_hit.mpr ⟨hz',w,(mem_inter.mp hw).1,ha⟩,
            mem_hit.mpr ⟨hz',w,(mem_inter.mp hw).2,ha⟩⟩
        have hle := (he _ (inter_subset_left.trans hi) (ii.sub inter_subset_left)).trans
          (card_le_card hs)
        have := card_union_add_card_inter I U
        have := card_union_add_card_inter (hit G X I) (hit G X U)
        omega
  obtain ⟨U,hu,hc,hb⟩ := cover X (Subset.refl _)
  exact (card_le_card hc).trans (hb.trans (card_le_card hu))


theorem loss (ht : G.CliqueFree 3) (he : Exp G R Q) (P : Finset V) :
    cut G P Q + cut G P R ≤ P.card * Q.card := by
  unfold cut
  rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x _
  have h := he (nb G R x) (filter_subset _ _) (nb_ind ht R x)
  have hd : Disjoint (nb G Q x) (hit G Q (nb G R x)) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨_,z,hz',ha⟩ := mem_hit.mp hz
    exact noTri ht (mem_filter.mp hy).2 (mem_filter.mp hz').2 ha
  have hs : nb G Q x ∪ hit G Q (nb G R x) ⊆ Q :=
    union_subset (filter_subset _ _) (fun _ hz => (mem_hit.mp hz).1)
  have := card_le_card hs
  rw [card_union_of_disjoint hd] at this
  omega

def Cost (G : SimpleGraph V) [DecidableRel G.Adj] (P Q R : Finset V) :=
  cut G P Q + cut G P R + cut G Q R

omit [DecidableEq V] in
theorem swapCost (G : SimpleGraph V) [DecidableRel G.Adj] (P Q R : Finset V) :
    Cost G P Q R = Cost G Q P R := by
  unfold Cost
  rw [cut_symm G P Q]
  omega

theorem reduce (ht : G.CliqueFree 3) (hp : Exp G R P)
    (hy : Y ⊆ Q) (he : Exp G R Y) (hx : X ⊆ P) {b : ℕ}
    (h : Cost G X Y R ≤ X.card * Y.card + b) :
    Cost G P Q R ≤ P.card * Q.card + b := by
  have hq := loss ht hp (Q \ Y)
  have hr := loss ht he (P \ X)
  rw [cut_symm G _ P] at hq
  have eq1 : (Q \ Y).card * P.card + Y.card * P.card = Q.card * P.card := by
    rw [← add_mul,card_sdiff_add_card_eq_card hy]
  have eq2 : (P \ X).card * Y.card + X.card * Y.card = P.card * Y.card := by
    rw [← add_mul,card_sdiff_add_card_eq_card hx]
  rw [mul_comm Y.card, mul_comm Q.card] at eq1
  unfold Cost at *
  rw [cut_split' G P hy,cut_split G R hy,cut_split G Y hx,cut_split G R hx]
  omega

def NoTwo (G : SimpleGraph V) (R : Finset V) :=
  ∀ A ⊆ R, ∀ B ⊆ R, Ind G A → Ind G B → A ∪ B ≠ R

theorem pair_lt (ht : G.CliqueFree 3) (hn : NoTwo G R) {x y : V} (ha : G.Adj x y) :
    (nb G R x).card + (nb G R y).card < R.card := by
  rw [← card_union_of_disjoint (nb_disj ht R ha)]
  exact card_lt_card (lt_of_le_of_ne (show _ ⊆ R from union_subset (filter_subset _ _) (filter_subset _ _))
    (hn _ (filter_subset _ _) _ (filter_subset _ _) (nb_ind ht R x) (nb_ind ht R y)))

theorem ind_small (ht : G.CliqueFree 3) (hn : NoTwo G R) (hs : A ⊆ R)
    (hi : Ind G A) : A.card + 3 ≤ R.card := by
  have hbad : ¬Ind G (R \ A) := fun h =>
    hn _ hs _ sdiff_subset hi h (union_sdiff_of_subset hs)
  unfold Ind at hbad
  push Not at hbad
  obtain ⟨x,hx,y,hy,ha⟩ := hbad
  by_contra! h
  have hxy : ({x,y} : Finset V) ⊆ R \ A :=
    insert_subset hx (singleton_subset_iff.mpr hy)
  have heq : ({x,y} : Finset V) = R \ A := by
    apply eq_of_subset_of_card_le hxy
    rw [card_pair ha.ne,card_sdiff_of_subset hs]
    omega
  let L := A.filter (G.Adj x)
  have l : Ind G (insert x (A \ L)) := by
    intro a ha' b hb hab
    rcases mem_insert.mp ha' with rfl | ma <;> rcases mem_insert.mp hb with rfl | mb
    · exact hab.ne rfl
    · exact (mem_sdiff.mp mb).2 (mem_filter.mpr ⟨(mem_sdiff.mp mb).1,hab⟩)
    · exact (mem_sdiff.mp ma).2 (mem_filter.mpr ⟨(mem_sdiff.mp ma).1,hab.symm⟩)
    · exact hi (mem_sdiff.mp ma).1 (mem_sdiff.mp mb).1 hab
  have r : Ind G (insert y L) := by
    apply (nb_ind ht R x).sub
    exact insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,ha⟩)
      fun _ hz => mem_filter.mpr ⟨hs (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  apply hn _ (insert_subset (mem_sdiff.mp hx).1 (sdiff_subset.trans hs))
    _ (insert_subset (mem_sdiff.mp hy).1 ((filter_subset _ _).trans hs)) l r
  ext z
  have hz : z ∈ ({x,y} : Finset V) ↔ z ∈ R \ A := by rw [heq]
  simp only [mem_insert,mem_singleton,mem_union,mem_sdiff,L,mem_filter] at *
  grind

end Five
open SimpleGraph Finset
namespace Five
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {P Q R X : Finset V}

/-- Charge all retained columns to a selected set of rows. A column meeting any
row in the graph has residual size strictly less than s minus the row size. -/
theorem price (ht : G.CliqueFree 3) (hn : NoTwo G R)
    (hp : Exp G R P) (hq : Exp G R Q) (hx : X ⊆ P)
    {t d b : ℕ} (htx : ∀ x ∈ X, (nb G R x).card = t)
    (hd : R.card ≤ t+d+1)
    (hc : ∀ y ∈ Q, (nb G R y).card ≤ d+X.card+1)
    (hb : X.card*t + R.card*d +
      (Q.filter fun y => d+X.card < (nb G R y).card).card ≤ b) :
    Cost G P Q R ≤ P.card*Q.card + b := by
  obtain ⟨Y,hy,he,hs⟩ := thin hq
  apply reduce ht hp hy he hx
  have hw : cut G X R = X.card*t := by
    unfold cut
    rw [sum_congr rfl htx,sum_const,smul_eq_mul]
  let f := fun y => d+X.card < (nb G R y).card
  have aux (y : V) (hm : y ∈ Y) :
      (nb G X y).card + (nb G R y).card ≤ d+X.card + (if f y then 1 else 0) := by
    by_cases h : (nb G R y).card ≤ d
    · have := card_le_card (filter_subset (G.Adj y) X)
      unfold nb
      unfold nb at h
      omega
    have hz : (nb G X y).card = 0 := by
      apply card_eq_zero.mpr
      refine eq_empty_of_forall_notMem fun x h' => ?_
      obtain ⟨hmx,ha⟩ := mem_filter.mp h'
      have := pair_lt ht hn ha
      rw [htx x hmx] at this
      omega
    have := hc y (hy hm)
    unfold f
    split <;> omega
  have hsum : cut G Y X + cut G Y R ≤ Y.card * (d+X.card) + (Y.filter f).card := by
    have h := sum_le_sum aux
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at h
    simpa only [cut,sum_boole,Nat.cast_id] using h
  have hsub := card_le_card (show Y.filter f ⊆ Q.filter f from
    fun _ h => mem_filter.mpr ⟨hy (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have := Nat.mul_le_mul_right d hs
  unfold Cost
  rw [cut_symm G X Y]
  rw [mul_add,mul_comm Y.card X.card] at hsum
  change X.card*t + R.card*d + (Q.filter f).card ≤ b at hb
  omega

def topRows (G : SimpleGraph V) [DecidableRel G.Adj] (R P : Finset V) :=
  P.filter fun x => R.card-3 < (nb G R x).card + 1

theorem ordered (ht : G.CliqueFree 3) (hn : NoTwo G R)
    (hp : Exp G R P) (hq : Exp G R Q) (hs : 8 ≤ R.card)
    (ho : (topRows G R Q).card ≤ (topRows G R P).card) :
    Cost G P Q R ≤ P.card*Q.card + (R.card*(R.card-4)-1) := by
  let A := topRows G R P
  have sub : A ⊆ P := filter_subset _ _
  have small (x : V) : (nb G R x).card + 3 ≤ R.card :=
    ind_small ht hn (filter_subset _ _) (nb_ind ht R x)
  have full (x : V) (hx : x ∈ A) : (nb G R x).card = R.card-3 := by
    have := (mem_filter.mp hx).2
    have := small x
    omega
  change (topRows G R Q).card ≤ A.card at ho
  have few (d k : ℕ) (h : R.card ≤ d+k+4) :
      (Q.filter fun y => d+k < (nb G R y).card).card ≤ A.card := by
    apply le_trans _ ho
    apply card_le_card
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,by omega⟩
  have none (d k : ℕ) (h : R.card ≤ d+k+3) :
      (Q.filter fun y => d+k < (nb G R y).card).card = 0 := by
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have := (mem_filter.mp hy).2
    have := small y
    omega
  by_cases many : R.card-5 ≤ A.card
  · obtain ⟨X,hx,hk⟩ := exists_subset_card_eq many
    apply price ht hn hp hq (hx.trans sub) (d := 2) (fun x h => full x (hx h)) (by omega)
    · intro y _
      have := small y
      omega
    · rw [none 2 X.card (by omega),hk]
      have h1 : R.card-5+5 = R.card := by omega
      have h2 : R.card-3+3 = R.card := by omega
      have h3 : R.card-4+4 = R.card := by omega
      have ha := congrArg (fun z => z*(R.card-3)) h1
      have hb := congrArg (fun z => R.card*z) h2
      have hc := congrArg (fun z => R.card*z) h3
      rw [add_mul] at ha
      rw [mul_add] at hb hc
      omega
  by_cases pos : 0 < A.card
  · apply price ht hn hp hq sub (d := R.card-4-A.card) full (by omega)
    · intro y _
      have := small y
      omega
    · have h := few (R.card-4-A.card) A.card (by omega)
      have ha : A.card*(R.card-3)+A.card*3 = A.card*R.card := by
        rw [← mul_add]; congr 1; omega
      have hb : R.card*(R.card-4-A.card)+A.card*R.card = R.card*(R.card-4) := by
        rw [mul_comm A.card,← mul_add]; congr 1; omega
      omega
  have cap (y : V) (hy : y ∈ Q) : (nb G R y).card ≤ R.card-4 := by
    by_contra! h
    have := card_pos.mpr (show (topRows G R Q).Nonempty from
      ⟨y,mem_filter.mpr ⟨hy,by omega⟩⟩)
    omega
  by_cases large : ∃ x ∈ P, R.card-4 ≤ (nb G R x).card
  · obtain ⟨x,hx,hx'⟩ := large
    have eq : (nb G R x).card = R.card-4 := by
      by_contra h
      exact pos (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩)
    apply price ht hn hp hq (singleton_subset_iff.mpr hx) (t := R.card-4) (d := R.card-5)
      (by simpa using eq) (by omega)
    · intro y hy
      rw [card_singleton]
      have := cap y hy
      omega
    · rw [card_singleton,one_mul]
      have := few (R.card-5) 1 (by omega)
      have he : R.card*(R.card-5)+R.card = R.card*(R.card-4) := by
        rw [← mul_add_one]; congr 1; omega
      omega
  · push Not at large
    obtain ⟨Y,hy,he,hc⟩ := thin hp
    rw [swapCost,mul_comm P.card]
    apply reduce ht hq hy he (empty_subset Q)
    have h : cut G Y R ≤ Y.card*(R.card-5) := by
      unfold cut
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun y h => by have := large y (hy h); omega
    have heq : R.card*(R.card-5)+R.card = R.card*(R.card-4) := by
      rw [← mul_add_one]; congr 1; omega
    have := Nat.mul_le_mul_right (R.card-5) hc
    simp only [Cost,cut, sum_empty,card_empty,zero_mul,zero_add]
    unfold cut at h
    omega

/-- Uniform surplus estimate, with no distinctness requirement on labels. -/
theorem surplus_thm (ht : G.CliqueFree 3) (hn : NoTwo G R)
    (hp : Exp G R P) (hq : Exp G R Q) (hs : 8 ≤ R.card) :
    Cost G P Q R ≤ P.card*Q.card + (R.card*(R.card-4)-1) := by
  rcases le_total (topRows G R Q).card (topRows G R P).card with h|h
  · exact ordered ht hn hp hq hs h
  · rw [swapCost,mul_comm P.card]
    exact ordered ht hn hq hp hs h
end Five
open Finset SimpleGraph
namespace Five
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {P Q R A B X Y : Finset V}

omit [DecidableEq V] in
theorem cut_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cut G univ univ = 2*G.edgeSet.ncard := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  rfl

omit [DecidableEq V] in
/-- Linear tangent bound with integral degree correction. -/
theorem square_bound {m : ℕ}
    (h : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      (nb G R x).card + (nb G R y).card ≤ m) (k : ℕ) :
    2*(2*k+1)*cut G R R ≤ m*cut G R R + 2*R.card*(k*(k+1)) := by
  let d := fun x => (nb G R x).card
  have swap : (∑ x ∈ R, ∑ y ∈ nb G R x, d y) = ∑ x ∈ R, d x*d x := by
    simp only [nb,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    have eq : (∑ x ∈ R, if G.Adj x y then d y else 0) =
        ∑ x ∈ R, if G.Adj y x then d y else 0 :=
      sum_congr rfl fun x _ => by
        simp only [G.adj_comm x y]
    rw [eq,← sum_filter,sum_const,smul_eq_mul]
    rfl
  have h1 (x : V) (hx : x ∈ R) :
      d x*d x + (∑ y ∈ nb G R x, d y) ≤ m*d x := by
    have hh : (∑ y ∈ nb G R x, (d x + d y)) ≤ ∑ _y ∈ nb G R x, m :=
      sum_le_sum fun y hy => h x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm _ m] at hh
    exact hh
  have h2 (x : V) (_ : x ∈ R) : (2*k+1)*d x ≤ d x*d x + k*(k+1) := by
    by_cases hlt : d x ≤ k
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hlt
      rw [ha]
      nlinarith
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ d x by omega)
      rw [ha]
      nlinarith
  have g := sum_le_sum h1
  have f := sum_le_sum h2
  rw [sum_add_distrib,swap,← mul_sum] at g
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at f
  change 2*(2*k+1)*(∑ x ∈ R,d x) ≤ m*(∑ x ∈ R,d x) + 2*R.card*(k*(k+1))
  rw [mul_assoc,mul_assoc 2 R.card]
  omega

structure Best (G : SimpleGraph V) (P Q R : Finset V) [Fintype V] : Prop where
  left : Ind G P
  right : Ind G Q
  dis : Disjoint P Q
  rest : R = univ \ (P ∪ Q)
  best : ∀ X Y : Finset V, Ind G X → Ind G Y → Disjoint X Y → X.card + Y.card ≤ P.card + Q.card

variable [Fintype V]

theorem exists_best (G : SimpleGraph V) : ∃ P Q R, Best G P Q R := by
  classical
  let F : Finset (Finset V × Finset V) :=
    univ.filter fun p => Ind G p.1 ∧ Ind G p.2 ∧ Disjoint p.1 p.2
  have hi : Ind G ∅ := by simp [Ind]
  have hn : F.Nonempty := ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,hi,hi,disjoint_empty_left _⟩⟩
  obtain ⟨⟨P,Q⟩,hp,hmax⟩ := exists_max_image F (fun p => p.1.card+p.2.card) hn
  obtain ⟨_,hl,hr,hd⟩ := mem_filter.mp hp
  exact ⟨P,Q,_,hl,hr,hd,rfl,fun X Y l r d =>
    hmax (X,Y) (mem_filter.mpr ⟨mem_univ _,l,r,d⟩)⟩

omit [DecidableRel G.Adj] in
theorem Best.swap (h : Best G P Q R) : Best G Q P R :=
  ⟨h.right,h.left,h.dis.symm,by rw [h.rest,union_comm],by
    intro X Y l r d
    rw [add_comm Q.card]
    exact h.best _ _ l r d⟩

omit [DecidableRel G.Adj] in
theorem Best.expand (h : Best G P Q R) : Exp G R P := by
  intro I hs hi
  have hdis (x : V) (hx : x ∈ I) : x ∉ P ∧ x ∉ Q := by
    have := hs hx
    simpa [h.rest] using this
  let Z := P \ hit G P I
  have hz : Ind G (Z ∪ I) := by
    intro x hx y hy ha
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact h.left (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ha
    · exact (mem_sdiff.mp hx).2 (mem_hit.mpr ⟨(mem_sdiff.mp hx).1,y,hy,ha⟩)
    · exact (mem_sdiff.mp hy).2 (mem_hit.mpr ⟨(mem_sdiff.mp hy).1,x,hx,ha.symm⟩)
    · exact hi hx hy ha
  have hd : Disjoint (Z ∪ I) Q := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hx with hm|hm
    · exact disjoint_left.mp h.dis (mem_sdiff.mp hm).1 hy
    · exact (hdis x hm).2 hy
  have hc := h.best _ _ hz h.right hd
  have hd' : Disjoint Z I :=
    disjoint_left.mpr fun x hx hy => (hdis x hy).1 (mem_sdiff.mp hx).1
  rw [card_union_of_disjoint hd'] at hc
  have eq : Z.card + (hit G P I).card = P.card :=
    card_sdiff_add_card_eq_card (fun _ hx => (mem_hit.mp hx).1)
  omega

omit [DecidableRel G.Adj] in
theorem Best.notTwo (h : Best G P Q R) (hc : 5 ≤ G.chromaticNumber) : NoTwo G R := by
  intro A ha B hb ia ib eq
  have cover (x : V) (hp : x ∉ P) (hq : x ∉ Q) (hx : x ∉ A) : x ∈ B := by
    have hm : x ∈ R := by simp [h.rest,hp,hq]
    rw [← eq] at hm
    exact (mem_union.mp hm).resolve_left hx
  have hn : ¬ G.Colorable 4 := by
    rw [← chromaticNumber_le_iff_colorable, not_le, ← ENat.add_one_le_iff (ENat.natCast_ne_top 4)]
    exact hc
  apply hn
  refine ⟨Coloring.mk (fun x => if x ∈ P then 0 else if x ∈ Q then 1 else
    if x ∈ A then 2 else 3) ?_⟩
  intro x y he
  split_ifs <;> try decide
  · exact (h.left (show x ∈ P by assumption) (show y ∈ P by assumption) he).elim
  · exact (h.right (show x ∈ Q by assumption) (show y ∈ Q by assumption) he).elim
  · exact (ia (show x ∈ A by assumption) (show y ∈ A by assumption) he).elim
  · exact (ib (cover x (by assumption) (by assumption) (by assumption))
      (cover y (by assumption) (by assumption) (by assumption)) he).elim

theorem Best.total (h : Best G P Q R) :
    cut G univ univ = 2*Cost G P Q R + cut G R R := by
  have h1 : P ∪ Q ⊆ (univ : Finset V) := subset_univ _
  have h2 : P ⊆ P ∪ Q := subset_union_left
  have he : (P ∪ Q) \ P = Q := by
    ext x
    have hh : x ∈ P → x ∉ Q := fun hx => Finset.disjoint_left.mp h.dis hx
    simp only [mem_sdiff,mem_union]
    tauto
  rw [cut_split G _ h1,← h.rest,cut_split G _ h2,he,
    cut_split' G R h1,cut_split' G Q h1,cut_split' G P h1,← h.rest,
    cut_split' G R h2,cut_split' G P h2,cut_split' G Q h2,he,
    cut_zero h.left,cut_zero h.right,cut_symm G R Q,cut_symm G R P,cut_symm G Q P]
  unfold Cost
  ring

omit [DecidableRel G.Adj] in
theorem Best.size (h : Best G P Q R) :
    R.card + (P.card+Q.card) = Fintype.card V := by
  rw [h.rest,← card_union_of_disjoint h.dis,card_sdiff_add_card_eq_card (subset_univ _),
    card_univ]

theorem Best.dense (h : Best G P Q R) (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber) (hs : 8 ≤ R.card) :
    2*G.edgeSet.ncard ≤ 2*(P.card*Q.card + (R.card*(R.card-4)-1)) + cut G R R := by
  rw [← cut_univ,h.total]
  have := surplus_thm ht (h.notTwo hc) h.expand h.swap.expand hs
  omega

theorem smallSides_thm {G : SimpleGraph (Fin 46)} (ht : G.CliqueFree 3)
    (hc : 5 ≤ G.chromaticNumber)
    (hs : ∀ A : Finset (Fin 46), Ind G A → A.card ≤ 19) : G.edgeSet.ncard ≤ 405 := by
  classical
  obtain ⟨P,Q,R,h⟩ := exists_best G
  have hsize := h.size
  rw [Fintype.card_fin] at hsize
  have hp := hs P h.left
  have hq := hs Q h.right
  by_contra! hbad
  have hge : 8 ≤ R.card := by omega
  have hle : R.card ≤ 10 := by
    by_contra! hr
    have hh := square_bound (G := G) (R := univ) (m := 35) (by
      intro x _ y _ ha
      exact (h.best _ _ (nb_ind ht _ x) (nb_ind ht _ y) (nb_disj ht _ ha)).trans
        (by omega)) 17
    rw [card_univ,Fintype.card_fin,cut_univ] at hh
    omega
  have hi := h.dense ht hc hge
  have hpair (x : Fin 46) (_ : x ∈ R) (y : Fin 46) (_ : y ∈ R) (ha : G.Adj x y) :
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
    rw [show P.card+Q.card = 38 by omega] at he
    omega
  · have hh := square_bound hpair 4
    rw [hr] at hh hi
    rw [show P.card+Q.card = 37 by omega] at he
    omega
  · have hh := square_bound hpair 4
    rw [hr] at hh hi
    rw [show P.card+Q.card = 36 by omega] at he
    omega
end Five
open SimpleGraph Finset
namespace Five

variable {n : ℕ}

def joinOne (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    SimpleGraph (Fin (n+1)) :=
  fromRel (Fin.cases (motive := fun _ => Fin (n+1) → Prop)
    (Fin.cases False (fun j => j ∈ A))
    (fun i => Fin.cases False (G.Adj i)))

@[simp] theorem succ_adj (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (i j : Fin n) :
    (joinOne G A).Adj i.succ j.succ ↔ G.Adj i j := by
  simp only [joinOne,fromRel_adj,Fin.cases_succ]
  exact ⟨fun h => h.2.elim id Adj.symm,fun h => ⟨Fin.succ_injective _ |>.ne h.ne, Or.inl h⟩⟩

@[simp] theorem zero_adj (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (i : Fin n) :
    (joinOne G A).Adj 0 i.succ ↔ i ∈ A := by
  simp [joinOne,fromRel_adj,(Fin.succ_ne_zero i).symm]

@[simp] theorem adj_zero (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (i : Fin n) :
    (joinOne G A).Adj i.succ 0 ↔ i ∈ A := by
  rw [adj_comm,zero_adj]

theorem join_free {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    (ht : G.CliqueFree 3) (ha : Ind G A) : (joinOne G A).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp hs
  cases x using Fin.cases <;> cases y using Fin.cases <;> cases z using Fin.cases <;>
    simp at hxy hxz hyz
  · exact ha hxy hxz hyz
  · exact ha hxy hyz hxz
  · exact ha hxz hyz hxy
  · exact noTri ht hxy hxz hyz

theorem matrixSum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    2*G.edgeSet.ncard = ∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0 := by
  rw [← cut_univ]
  simp only [cut,nb,card_eq_sum_ones,sum_filter]

theorem joined_count (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (joinOne G A).edgeSet.ncard = G.edgeSet.ncard + A.card := by
  classical
  have h := matrixSum (joinOne G A)
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.sum_univ_succ, (joinOne G A).irrefl, ite_false, zero_add,zero_adj,adj_zero,
    succ_adj,sum_add_distrib] at h
  have c : (∑ x : Fin n, if x ∈ A then (1 : ℕ) else 0) = A.card := by
    simp
  rw [c,← matrixSum] at h
  omega

/-- Descend by one at order 46. The upper bound at order 47 is an explicit input. -/
theorem descend_thm (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    406 ∈ Erdos1011.thresholds 5 46 := by
  apply Erdos1011.upper_transfer (U := 405)
  intro G hc ht
  by_cases hs : ∀ A : Finset (Fin 46), Ind G A → A.card ≤ 19
  · exact smallSides_thm ht hc hs
  push Not at hs
  obtain ⟨A,ha,hl⟩ := hs
  let f : G →g joinOne G A := ⟨Fin.succ,fun {_ _} h => (succ_adj _ _ _ _).mpr h⟩
  have hh := hc.trans (chromaticNumber_mono_of_hom f)
  by_contra! h
  exact prev (joinOne G A) (by rw [joined_count]; omega) hh (join_free ht ha)
end Five
open SimpleGraph
namespace Five.Example

def step (n : ℕ) (g : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  if x = 2*n then decide (n ≤ y ∧ y < 2*n)
  else if y = 2*n then decide (n ≤ x ∧ x < 2*n)
  else if n ≤ x then if n ≤ y then false else g (x-n) y
  else if n ≤ y then g x (y-n) else g x y

def Impossible (k n : ℕ) (g : ℕ → ℕ → Bool) :=
  ∀ c : ℕ → Fin k, (∀ x < n, ∀ y < n, g x y = true → c x ≠ c y) → False

/-- The Mycielski step. Move the apex colour to the last index and then
replace it on the old vertices by the colour of the corresponding shadow. -/
theorem raise {n k : ℕ} {g : ℕ → ℕ → Bool} (hn : 0 < n) (h : Impossible k n g) :
    Impossible (k+1) (2*n+1) (step n g) := by
  intro c hc
  let e := Equiv.swap (c (2*n)) (Fin.last k)
  let a := fun x => e (c x)
  have last : a (2*n) = Fin.last k := by simp [a,e]
  have good (x : ℕ) (hx : x < 2*n+1) (y : ℕ) (hy : y < 2*n+1)
      (hg : step n g x y = true) : a x ≠ a y := e.injective.ne (hc x hx y hy hg)
  let b := fun x => if a x = Fin.last k then a (n+x) else a x
  have bound (x : ℕ) (hx : x < n) : (b x).val < k := by
    have ne : a (n+x) ≠ Fin.last k := by
      rw [← last]
      apply good (n+x) (by omega) (2*n) (by omega)
      simp [step,show n+x ≠ 2*n by omega,show n+x < 2*n by omega]
    have hn : b x ≠ Fin.last k := by unfold b; split <;> assumption
    have hne : (b x).val ≠ k := fun he => hn (Fin.ext he)
    omega
  let d : ℕ → Fin k := fun x => if hx : x < n then ⟨(b x).val,bound x hx⟩
    else ⟨(b 0).val,bound 0 (by omega)⟩
  apply h d
  intro x hx y hy hg hd
  have eq : b x = b y := by
    apply Fin.ext
    simpa [d,hx,hy] using congrArg Fin.val hd
  have base : a x ≠ a y := by
    apply good x (by omega) y (by omega)
    simp [step,show x ≠ 2*n by omega,show y ≠ 2*n by omega,
      not_le.mpr hx,not_le.mpr hy,hg]
  unfold b at eq
  split_ifs at eq with ex ey
  · exact base (ex.trans ey.symm)
  · apply good (n+x) (by omega) y (by omega) _ eq
    simp [step,show n+x ≠ 2*n by omega,show y ≠ 2*n by omega,not_le.mpr hy,hg]
  · apply good x (by omega) (n+y) (by omega) _ eq
    simp [step,show x ≠ 2*n by omega,show n+y ≠ 2*n by omega,not_le.mpr hx,hg]
  · exact base eq

def seed (x y : ℕ) := decide (x ≠ y)
def base := step 11 (step 5 (step 2 seed))

theorem hard : Impossible 4 23 base := by
  have h : Impossible 1 2 seed := fun c hc =>
    hc 0 (by decide) 1 (by decide) (by decide) (Subsingleton.elim _ _)
  exact raise (by decide) (raise (by decide) (raise (by decide) h))

def proj (x : Fin 46) : Fin 23 :=
  if h : x.val < 23 then ⟨x.val,h⟩ else if x.val < 37 then 22 else 21

def H : SimpleGraph (Fin 23) := fromRel fun x y => base x.val y.val = true
def W : SimpleGraph (Fin 46) := H.comap proj

instance : DecidableRel H.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (base i.val j.val = true ∨ base j.val i.val = true)))
instance : DecidableRel W.Adj := fun i j =>
  inferInstanceAs (Decidable (H.Adj (proj i) (proj j)))

theorem chrom : 5 ≤ W.chromaticNumber := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp
    (show W.chromaticNumber ≤ (↑(4 : ℕ) : ℕ∞) from Order.le_of_lt_add_one h)
  let f : ℕ → Fin 46 := fun i => ⟨i%46,Nat.mod_lt _ (by decide)⟩
  apply hard (fun x => c (f x))
  intro x hx y hy he
  have px : (proj (f x)).val = x := by simp [proj,f,Nat.mod_eq_of_lt (show x < 46 by omega),hx]
  have py : (proj (f y)).val = y := by simp [proj,f,Nat.mod_eq_of_lt (show y < 46 by omega),hy]
  have irr : ∀ i : Fin 23, base i.val i.val = false := by decide
  apply c.valid
  change H.Adj (proj (f x)) (proj (f y))
  have ha : base (proj (f x)).val (proj (f y)).val = true := by rwa [px,py]
  refine ⟨fun h => ?_,Or.inl ha⟩
  rw [h,irr] at ha
  contradiction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem free : W.CliqueFree 3 := by
  have h : ∀ a b c : Fin 23, H.Adj a b → H.Adj a c → ¬H.Adj b c := by decide +kernel
  intro s hs
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp hs
  exact h (proj x) (proj y) (proj z) hxy hxz hyz

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem count : W.edgeSet.ncard = 405 := by
  rw [← coe_edgeFinset,Set.ncard_coe_finset]
  decide +kernel

theorem lower_thm {m : ℕ} (hm : m ∈ Erdos1011.thresholds 5 46) : 406 ≤ m := by
  have := Erdos1011.lower_transfer W chrom free hm
  rw [count] at this
  omega

end Five.Example

/-- The exact five-colour triangle threshold at order 46, given the order-47 upper bound. -/
theorem Five.exact46_thm (prev : 426 ∈ Erdos1011.thresholds 5 47) :
    IsLeast (Erdos1011.thresholds 5 46) 406 :=
  ⟨Five.descend_thm prev,fun _ hm => Five.Example.lower_thm hm⟩

end
