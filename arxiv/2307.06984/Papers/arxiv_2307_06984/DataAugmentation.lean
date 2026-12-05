module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tereso del Rio, Matthew England, "Data
   Augmentation for Mathematical Objects", arXiv:2307.06984, https://arxiv.org/abs/2307.06984.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2307_06984.CADSymmetry
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Group-Equivariant Dataset Balancing, Full-Orbit Augmentation, and Classifier Baselines

This module formalizes the mathematical properties of equivariant data balancing, full-orbit data
augmentation, classifier accuracy baselines, and commutative symbolic-expression augmentation from
Tereso del Rio and Matthew England, *Data Augmentation for Mathematical Objects*
(`arXiv:2307.06984`, Sections 1.2, 2.3, 3, 4, and 5.3).

## Main definitions

* `classCount`, `IsPerfectlyBalanced`, `IsBalancedWithinOne`: class-frequency measures on a
  labelled dataset `D : Multiset (X × L)`.
* `IsSimplyTransitive G L`: free and transitive action of a group `G` on a label space `L`.
* `orbitMultiset`, `augmentDataset`, `augmentCADDataset`: full `G`-orbit data augmentation.
* `datasetAccuracy`: empirical classification accuracy of `h : X → L` on a labelled dataset `D`.
* `SymExpr`, `SymExpr.toMvPolynomial`, `SymExpr.swapRoot`, `SymExpr.CommEquiv`: symbolic
  arithmetic expression trees for commutative-operand augmentation (Section 5.3).

## Main results

* `card_augmentDataset`, `classCount_augmentDataset`, `isPerfectlyBalanced_augmentDataset`:
  full `G`-orbit augmentation multiplies dataset size by `|G|` and yields a perfectly balanced
  dataset with every label appearing exactly `D.card` times (Sections 1.2 & 3.2).
* `valid_augmentDataset`, `isOptimalOrdering_augmentCADDataset`: equivariant augmentation
  preserves valid / optimal labels with zero additional CAD computation (Sections 1.2 & 3.2).
* `uniformRandomRelabel_label_dist`: sampling a uniform random group element via
  `Cslib.Probability.PMF.uniformOfFintype` maps any instance label to the uniform distribution
  on `L` (Section 3.1).
* `exists_balanced_relabel`: deterministic per-instance group relabelling balances any dataset
  to within `1` (and to exact equality `N / |L|` whenever `|L| ∣ N`) without changing dataset size
  (Sections 1.2 & 3.1).
* `datasetAccuracy_const_augmentDataset`, `datasetAccuracy_equivariant_augmentDataset`,
  `uniformRandom_hit_prob_three`: constant-classifier collapse to `1 / |L|` on augmented data,
  exact accuracy invariance of equivariant classifiers, and the `1 / 6 ≈ 0.17` uniform random
  baseline for three-variable CAD ordering selection (Section 4).
* `SymExpr.CommEquiv.toMvPolynomial_eq`: swapping operands of `+` or `*` anywhere in an
  expression tree preserves polynomial denotation (Section 5.3).
-/

public section

open Function Multiset Cslib.Probability.PMF

namespace Papers.arxiv_2307_06984

/-! ### Labelled datasets and class counts -/

/-- Number of instances in a labelled dataset `D` carrying label `l`. -/
def classCount {X L : Type*} [DecidableEq L] (D : Multiset (X × L)) (l : L) : ℕ :=
  (D.filter fun p ↦ p.2 = l).card

/-- A labelled dataset is *perfectly balanced* if every label occurs the same number of times. -/
def IsPerfectlyBalanced {X L : Type*} [DecidableEq L] (D : Multiset (X × L)) : Prop :=
  ∀ l₁ l₂ : L, classCount D l₁ = classCount D l₂

/-- A labelled dataset is *balanced within one* if every label count lies in
`{⌊|D| / |L|⌋, ⌊|D| / |L|⌋ + 1}`. -/
def IsBalancedWithinOne {X L : Type*} [Fintype L] [DecidableEq L] (D : Multiset (X × L)) : Prop :=
  ∀ l : L, D.card / Fintype.card L ≤ classCount D l ∧
    classCount D l ≤ D.card / Fintype.card L + 1

@[simp]
theorem classCount_zero {X L : Type*} [DecidableEq L] (l : L) :
    classCount (0 : Multiset (X × L)) l = 0 := by
  simp [classCount]

theorem classCount_add {X L : Type*} [DecidableEq L] (D₁ D₂ : Multiset (X × L)) (l : L) :
    classCount (D₁ + D₂) l = classCount D₁ l + classCount D₂ l := by
  simp [classCount, Multiset.filter_add]

theorem classCount_eq_count {X L : Type*} [DecidableEq L] (D : Multiset (X × L)) (l : L) :
    classCount D l = (D.map Prod.snd).count l := by
  induction D using Multiset.induction_on with
  | empty => simp [classCount]
  | cons p D ih =>
    simp only [classCount] at ih
    simp only [classCount, Multiset.filter_cons, Multiset.map_cons, Multiset.count_cons]
    split_ifs with h1 h2 h2
    · simp [ih]
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · simp [ih]

/-- The class counts across all labels sum to the total size of the dataset. -/
theorem sum_classCount {X L : Type*} [Fintype L] [DecidableEq L] (D : Multiset (X × L)) :
    ∑ l : L, classCount D l = D.card := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons p D ih =>
    have hstep (l : L) :
        classCount (p ::ₘ D) l = (if p.2 = l then 1 else 0) + classCount D l := by
      simp only [classCount, Multiset.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ih, Multiset.card_cons]
    simp [Nat.add_comm]

/-- In a perfectly balanced dataset over a finite label type, `|L| * classCount D l = |D|`. -/
theorem card_mul_classCount_of_isPerfectlyBalanced {X L : Type*} [Fintype L] [DecidableEq L]
    {D : Multiset (X × L)} (hbal : IsPerfectlyBalanced D) (l : L) :
    Fintype.card L * classCount D l = D.card := by
  have hsum := sum_classCount D
  have hconst : ∑ l' : L, classCount D l' = ∑ _l' : L, classCount D l :=
    Finset.sum_congr rfl fun l' _ ↦ hbal l' l
  rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact hsum

/-! ### Simply transitive group actions on labels -/

/-- A monoid/group action `MulAction G L` is *simply transitive* (a `G`-torsor) if for every pair
of labels `l₁, l₂ ∈ L`, there is a unique group element `g ∈ G` with `g • l₁ = l₂`. -/
def IsSimplyTransitive (G L : Type*) [Monoid G] [MulAction G L] : Prop :=
  ∀ l₁ l₂ : L, ∃! g : G, g • l₁ = l₂

/-- Left multiplication of any group `G` on itself is simply transitive. -/
theorem isSimplyTransitive_self (G : Type*) [Group G] : IsSimplyTransitive G G := by
  intro l₁ l₂
  refine ⟨l₂ * l₁⁻¹, ?_, ?_⟩
  · simp [smul_eq_mul]
  · intro g hg
    simp only [smul_eq_mul] at hg
    rw [← hg, mul_inv_cancel_right]

/-- The bijection `G ≃ L` given by `g ↦ g • l` for a simply transitive action. -/
noncomputable def IsSimplyTransitive.orbitEquiv {G L : Type*} [Monoid G] [MulAction G L]
    (hst : IsSimplyTransitive G L) (l : L) : G ≃ L :=
  Equiv.ofBijective (fun g : G ↦ g • l)
    ⟨fun g₁ _ h ↦ (hst l (g₁ • l)).unique rfl h.symm,
      fun l' ↦ let ⟨g, hg, _⟩ := hst l l'; ⟨g, hg⟩⟩

@[simp]
theorem IsSimplyTransitive.orbitEquiv_apply {G L : Type*} [Monoid G] [MulAction G L]
    (hst : IsSimplyTransitive G L) (l : L) (g : G) :
    hst.orbitEquiv l g = g • l := by
  rfl

/-- For a simply transitive action of a finite group `G` on a finite label set `L`, `|G| = |L|`. -/
theorem IsSimplyTransitive.card_eq {G L : Type*} [Monoid G] [Fintype G] [Fintype L]
    [MulAction G L] (hst : IsSimplyTransitive G L) [Nonempty L] :
    Fintype.card G = Fintype.card L := by
  obtain ⟨l⟩ := ‹Nonempty L›
  exact Fintype.card_congr (hst.orbitEquiv l)

/-! ### Full-orbit data augmentation (Sections 1.2 & 3.2) -/

/-- The full `G`-orbit of a single labelled instance `p = (x, l)`. -/
def orbitMultiset (G : Type*) [Monoid G] [Fintype G] {X L : Type*}
    (actX : G → X → X) [MulAction G L] (p : X × L) : Multiset (X × L) :=
  (Finset.univ : Finset G).val.map fun g ↦ (actX g p.1, g • p.2)

/-- Full `G`-orbit augmentation of a labelled dataset `D`, replacing each instance `(x, l)` by
all `|G|` transformed instances `(actX g x, g • l)`. -/
def augmentDataset (G : Type*) [Monoid G] [Fintype G] {X L : Type*}
    (actX : G → X → X) [MulAction G L] (D : Multiset (X × L)) : Multiset (X × L) :=
  D.bind (orbitMultiset G actX)

@[simp]
theorem card_orbitMultiset (G : Type*) [Monoid G] [Fintype G] {X L : Type*}
    (actX : G → X → X) [MulAction G L] (p : X × L) :
    (orbitMultiset G actX p).card = Fintype.card G := by
  simp [orbitMultiset]

/-- Full `G`-orbit augmentation multiplies the dataset size by `|G|` (`arXiv:2307.06984`,
Sections 1.2 & 3.2). -/
theorem card_augmentDataset (G : Type*) [Monoid G] [Fintype G] {X L : Type*}
    (actX : G → X → X) [MulAction G L] (D : Multiset (X × L)) :
    (augmentDataset G actX D).card = Fintype.card G * D.card := by
  simp [augmentDataset, Multiset.card_bind, card_orbitMultiset, mul_comm]

/-- For a simply transitive action, the labels in a single instance's `G`-orbit are pairwise
distinct and cover every label in `L` exactly once (`arXiv:2307.06984`, Section 3.2). -/
theorem orbit_labels_eq_univ (G : Type*) [Monoid G] [Fintype G] {X L : Type*} [Fintype L]
    (actX : G → X → X) [MulAction G L] (hst : IsSimplyTransitive G L) (p : X × L) :
    (orbitMultiset G actX p).map Prod.snd = (Finset.univ : Finset L).val := by
  classical
  have hmap : (orbitMultiset G actX p).map Prod.snd =
      (Finset.univ : Finset G).val.map (hst.orbitEquiv p.2) := by
    simp [orbitMultiset, Multiset.map_map]
  rw [hmap]
  have hfin : (Finset.univ : Finset G).map (hst.orbitEquiv p.2).toEmbedding = Finset.univ := by
    ext l
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨(hst.orbitEquiv p.2).symm l, Equiv.apply_symm_apply _ l⟩
  have hval := congrArg Finset.val hfin
  rw [Finset.map_val] at hval
  exact hval

/-- Every label appears exactly once in a single instance's `G`-orbit. -/
theorem classCount_orbitMultiset (G : Type*) [Monoid G] [Fintype G] {X L : Type*}
    [DecidableEq L] (actX : G → X → X) [MulAction G L] (hst : IsSimplyTransitive G L)
    (p : X × L) (l : L) :
    classCount (orbitMultiset G actX p) l = 1 := by
  have _ : Fintype L := Fintype.ofEquiv G (hst.orbitEquiv p.2)
  rw [classCount_eq_count, orbit_labels_eq_univ G actX hst p]
  exact Multiset.count_eq_one_of_mem (Finset.univ : Finset L).nodup (Finset.mem_univ l)

/-- **Full-orbit augmentation balance theorem** (`arXiv:2307.06984`, Sections 1.2 & 3.2):
in the full `G`-orbit augmentation of any dataset `D`, every label occurs exactly `D.card` times. -/
theorem classCount_augmentDataset (G : Type*) [Monoid G] [Fintype G] {X L : Type*}
    [DecidableEq L] (actX : G → X → X) [MulAction G L] (hst : IsSimplyTransitive G L)
    (D : Multiset (X × L)) (l : L) :
    classCount (augmentDataset G actX D) l = D.card := by
  induction D using Multiset.induction_on with
  | empty => simp [augmentDataset]
  | cons p D ih =>
    simp only [augmentDataset, Multiset.cons_bind, classCount_add]
    rw [classCount_orbitMultiset G actX hst p l, ← augmentDataset, ih, Multiset.card_cons,
      Nat.add_comm]

/-- Full `G`-orbit augmentation produces a perfectly balanced dataset for every input dataset `D`
(`arXiv:2307.06984`, Section 3.2). -/
theorem isPerfectlyBalanced_augmentDataset (G : Type*) [Monoid G] [Fintype G] {X L : Type*}
    [DecidableEq L] (actX : G → X → X) [MulAction G L]
    (hst : IsSimplyTransitive G L) (D : Multiset (X × L)) :
    IsPerfectlyBalanced (augmentDataset G actX D) := by
  intro l₁ l₂
  rw [classCount_augmentDataset G actX hst D l₁, classCount_augmentDataset G actX hst D l₂]

/-- **Soundness of equivariant augmentation** (`arXiv:2307.06984`, Abstract & Section 3.2):
if label validity is `G`-equivariant, every instance generated by `augmentDataset` carries a valid
label without requiring any further labelling. -/
theorem valid_augmentDataset (G : Type*) [Monoid G] [Fintype G] {X L : Type*}
    (actX : G → X → X) [MulAction G L] (isValid : X → L → Prop)
    (hequiv : ∀ g x l, isValid (actX g x) (g • l) ↔ isValid x l)
    {D : Multiset (X × L)} (hD : ∀ p ∈ D, isValid p.1 p.2) :
    ∀ q ∈ augmentDataset G actX D, isValid q.1 q.2 := by
  intro q hq
  rcases Multiset.mem_bind.mp hq with ⟨p, hp, hq'⟩
  rcases Multiset.mem_map.mp hq' with ⟨g, -, rfl⟩
  exact (hequiv g p.1 p.2).mpr (hD p hp)

/-! ### Probabilistic and deterministic dataset balancing (Sections 1.2 & 3.1) -/

/-- **Probabilistic balancing via random group action** (`arXiv:2307.06984`, Section 3.1):
applying a uniformly random group element `g ~ uniformOfFintype G` transforms any fixed label `l`
into a uniformly distributed label `uniformOfFintype L`. -/
theorem uniformRandomRelabel_label_dist (G : Type*) [Monoid G] [Fintype G] [Nonempty G]
    {L : Type*} [Fintype L] [Nonempty L] [MulAction G L]
    (hst : IsSimplyTransitive G L) (l : L) :
    (uniformOfFintype G).map (fun g : G ↦ g • l) = uniformOfFintype L :=
  uniformOfFintype_map_equiv (hst.orbitEquiv l)

private theorem card_filter_fin_mod (N k : ℕ) (hk : 0 < k) (r : Fin k) :
    (Finset.univ.filter (fun i : Fin N ↦ i.val % k = r.val)).card =
      N / k + if r.val < N % k then 1 else 0 := by
  set S := Finset.univ.filter (fun i : Fin N ↦ i.val % k = r.val)
  set m := N / k + if r.val < N % k then 1 else 0
  have hbij : S.card = (Finset.range m).card := by
    refine Finset.card_bij (fun i _ ↦ i.val / k) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
      simp only [Finset.mem_range, m]
      have hdiv : i.val = k * (i.val / k) + i.val % k := (Nat.div_add_mod i.val k).symm
      have hN : N = k * (N / k) + N % k := (Nat.div_add_mod N k).symm
      have hlt : i.val < N := i.isLt
      split_ifs with hr
      · by_contra hge
        push Not at hge
        have : k * (N / k + 1) ≤ k * (i.val / k) := Nat.mul_le_mul_left k hge
        have : N < k * (N / k + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          have : N % k < k := Nat.mod_lt N hk
          omega
        omega
      · by_contra hge
        push Not at hge
        have : k * (N / k) ≤ k * (i.val / k) := Nat.mul_le_mul_left k hge
        omega
    · intro i₁ hi₁ i₂ hi₂ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi₁ hi₂
      ext
      have h1 := (Nat.div_add_mod i₁.val k).symm
      have h2 := (Nat.div_add_mod i₂.val k).symm
      have hmul : k * (i₁.val / k) = k * (i₂.val / k) := congrArg (k * ·) hq
      omega
    · intro q hq
      simp only [Finset.mem_range, m] at hq
      have hval_lt : k * q + r.val < N := by
        have hN : N = k * (N / k) + N % k := (Nat.div_add_mod N k).symm
        split_ifs at hq with hr
        · by_cases hq' : q < N / k
          · have : q + 1 ≤ N / k := hq'
            have : k * (q + 1) ≤ k * (N / k) := Nat.mul_le_mul_left k this
            rw [Nat.mul_add, Nat.mul_one] at this
            have := r.isLt
            omega
          · have hqeq : q = N / k := by omega
            subst hqeq
            omega
        · have : q + 1 ≤ N / k := hq
          have : k * (q + 1) ≤ k * (N / k) := Nat.mul_le_mul_left k this
          rw [Nat.mul_add, Nat.mul_one] at this
          have := r.isLt
          omega
      refine ⟨⟨k * q + r.val, hval_lt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      · simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  rw [hbij, Finset.card_range]

/-- **Deterministic dataset balancing theorem** (`arXiv:2307.06984`, Sections 1.2 & 3.1):
for any dataset `D : List (X × L)` over a finite label set `L` with a simply transitive `G`-action,
there exists a per-instance group transform `g : Fin D.length → G` producing a relabelled dataset
of the *exact same size* `D.length` that is balanced within `1` and *perfectly balanced*
(`D.length / |L|` per class) whenever `|L| ∣ D.length`. -/
theorem exists_balanced_relabel (G : Type*) [Group G] {X L : Type*} [Fintype L] [Nonempty L]
    [DecidableEq L] (actX : G → X → X) [MulAction G L] (hst : IsSimplyTransitive G L)
    (D : List (X × L)) :
    ∃ g : Fin D.length → G,
      let D' : Multiset (X × L) :=
        Multiset.ofList (List.ofFn fun i : Fin D.length ↦ (actX (g i) (D[i]).1, g i • (D[i]).2))
      D'.card = D.length ∧
      IsBalancedWithinOne D' ∧
      (Fintype.card L ∣ D.length → ∀ l : L, classCount D' l = D.length / Fintype.card L) := by
  let k := Fintype.card L
  have hk : 0 < k := Fintype.card_pos
  let e : Fin k ≃ L := (Fintype.equivFin L).symm
  let target : Fin D.length → L := fun i ↦ e ⟨i.val % k, Nat.mod_lt _ hk⟩
  have hex : ∀ i : Fin D.length, ∃ g : G, g • (D[i]).2 = target i := fun i ↦
    let ⟨g, hg, _⟩ := hst (D[i]).2 (target i); ⟨g, hg⟩
  choose g hg using hex
  let D' : Multiset (X × L) :=
    Multiset.ofList (List.ofFn fun i : Fin D.length ↦ (actX (g i) (D[i]).1, g i • (D[i]).2))
  have hcard : D'.card = D.length := by simp [D']
  have hcnt : ∀ l : L, classCount D' l =
      D.length / k + if (e.symm l).val < D.length % k then 1 else 0 := by
    intro l
    rw [← card_filter_fin_mod D.length k hk (e.symm l), classCount_eq_count]
    have hmap : D'.map Prod.snd = Multiset.ofList (List.ofFn target) := by
      simp only [D', Multiset.map_coe, List.map_ofFn]
      exact congrArg Multiset.ofList (congrArg List.ofFn (funext fun i ↦ hg i))
    rw [hmap, Multiset.coe_count, List.count_eq_countP, List.countP_ofFn]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, target]
    constructor
    · intro h
      have := congrArg e.symm h
      simpa using congrArg Fin.val this
    · intro h
      have hfin : (⟨i.val % k, Nat.mod_lt _ hk⟩ : Fin k) = e.symm l := Fin.ext h
      simp [hfin]
  refine ⟨g, hcard, ?_, ?_⟩
  · intro l
    change D'.card / k ≤ classCount D' l ∧ classCount D' l ≤ D'.card / k + 1
    rw [hcard, hcnt l]
    split_ifs <;> omega
  · intro hdvd l
    change classCount D' l = D.length / k
    have hmod : D.length % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [hcnt l, hmod]

/-! ### Classifier accuracy, majority-class collapse, equivariance & random baseline (Section 4) -/

/-- Empirical accuracy of a classifier `h : X → L` on a labelled dataset `D`. -/
noncomputable def datasetAccuracy {X L : Type*} [DecidableEq L]
    (h : X → L) (D : Multiset (X × L)) : ℝ :=
  ((D.filter fun p ↦ h p.1 = p.2).card : ℝ) / (D.card : ℝ)

/-- The empirical accuracy of a constant classifier predicting `l₀` is the empirical frequency of
class `l₀`. -/
theorem datasetAccuracy_const {X L : Type*} [DecidableEq L]
    (l₀ : L) (D : Multiset (X × L)) :
    datasetAccuracy (fun _ ↦ l₀) D = (classCount D l₀ : ℝ) / (D.card : ℝ) := by
  unfold datasetAccuracy classCount
  have hfilt : (D.filter fun p : X × L ↦ l₀ = p.2) = D.filter fun p : X × L ↦ p.2 = l₀ :=
    Multiset.filter_congr fun p _ ↦ eq_comm
  rw [hfilt]

/-- **Majority-bias collapse on augmented data** (`arXiv:2307.06984`, Section 4):
any constant classifier achieves accuracy exactly `1 / |L|` on the full `G`-orbit augmented
dataset, regardless of how imbalanced the original dataset `D` was. -/
theorem datasetAccuracy_const_augmentDataset (G : Type*) [Monoid G] [Fintype G]
    {X L : Type*} [Fintype L] [Nonempty L] [DecidableEq L]
    (actX : G → X → X) [MulAction G L] (hst : IsSimplyTransitive G L)
    (l₀ : L) {D : Multiset (X × L)} (hD : D ≠ 0) :
    datasetAccuracy (fun _ ↦ l₀) (augmentDataset G actX D) = 1 / (Fintype.card L : ℝ) := by
  rw [datasetAccuracy_const, classCount_augmentDataset G actX hst D l₀,
    card_augmentDataset G actX D, hst.card_eq]
  have hDpos : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hD).ne'
  have hLpos : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp

/-- **Accuracy invariance of equivariant classifiers**: a `G`-equivariant classifier has identical
empirical accuracy on `D` and on its full `G`-orbit augmentation `augmentDataset G actX D`. -/
theorem datasetAccuracy_equivariant_augmentDataset (G : Type*) [Group G] [Fintype G] [Nonempty G]
    {X L : Type*} [DecidableEq L] (actX : G → X → X) [MulAction G L]
    (h : X → L) (heq : ∀ g x, h (actX g x) = g • h x) (D : Multiset (X × L)) :
    datasetAccuracy h (augmentDataset G actX D) = datasetAccuracy h D := by
  unfold datasetAccuracy
  have hfilt : ((augmentDataset G actX D).filter fun p ↦ h p.1 = p.2).card =
      Fintype.card G * (D.filter fun p ↦ h p.1 = p.2).card := by
    induction D using Multiset.induction_on with
    | empty => simp [augmentDataset]
    | cons p D ih =>
      simp only [augmentDataset, Multiset.cons_bind, Multiset.filter_add, Multiset.card_add]
      rw [← augmentDataset, ih, Multiset.filter_cons]
      have horb : ((orbitMultiset G actX p).filter fun q ↦ h q.1 = q.2).card =
          if h p.1 = p.2 then Fintype.card G else 0 := by
        unfold orbitMultiset
        rw [Multiset.filter_map]
        have hpred : (fun g : G ↦ h (actX g p.1) = g • p.2) = fun _ ↦ h p.1 = p.2 := by
          funext g
          rw [heq g p.1]
          exact propext (MulAction.injective g).eq_iff
        simp only [Function.comp_def, hpred]
        split_ifs with hp
        · simp [hp]
        · simp [hp]
      rw [horb]
      split_ifs with hp
      · simp [Nat.mul_add, Nat.add_comm]
      · simp
  rw [hfilt, card_augmentDataset]
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  by_cases hD : (D.card : ℝ) = 0
  · simp [hD]
  · field_simp

/-- **Uniform random classifier hit probability** (`arXiv:2307.06984`, Section 4, `main.tex:241`):
under `Cslib.Probability.PMF.uniformOfFintype L`, predicting a uniformly random label matches any
ground-truth label `y` with probability `1 / |L|`. -/
theorem uniformRandom_hit_prob {L : Type*} [Fintype L] [Nonempty L] (y : L) :
    ((uniformOfFintype L).toOuterMeasure {y}).toReal = 1 / (Fintype.card L : ℝ) := by
  classical
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hfilt : (Finset.univ.filter (fun x : L ↦ x ∈ ({y} : Set L))) = {y} := by
    ext x
    simp
  rw [hfilt, Finset.card_singleton]
  simp

/-- For six possible three-variable CAD orderings, a uniform random classifier has expected
accuracy `1 / 6` (which rounds to `0.17` to two decimal places; `arXiv:2307.06984`, Section 4). -/
theorem uniformRandom_hit_prob_three (π : VariableOrdering 3) :
    ((uniformOfFintype (VariableOrdering 3)).toOuterMeasure {π}).toReal = 1 / 6 ∧
      |(1 : ℝ) / 6 - 17 / 100| < 1 / 200 := by
  refine ⟨?_, by norm_num⟩
  rw [uniformRandom_hit_prob, card_variableOrdering_three]
  norm_num

/-! ### Specialization to CAD polynomial-ordering datasets (Sections 1.2, 2.3 & 3) -/

/-- Full `S_n`-orbit augmentation of a dataset of labelled `n`-variable polynomial CAD problems. -/
noncomputable def augmentCADDataset {n : ℕ}
    (D : Multiset (Finset (MvPolynomial (Fin n) ℝ) × VariableOrdering n)) :
    Multiset (Finset (MvPolynomial (Fin n) ℝ) × VariableOrdering n) :=
  augmentDataset (Equiv.Perm (Fin n)) renamePolySet D

/-- Full `S_n`-orbit augmentation of a CAD dataset multiplies size by `n!`. -/
theorem card_augmentCADDataset {n : ℕ}
    (D : Multiset (Finset (MvPolynomial (Fin n) ℝ) × VariableOrdering n)) :
    (augmentCADDataset D).card = Nat.factorial n * D.card := by
  rw [augmentCADDataset, card_augmentDataset, card_variableOrdering]

/-- For three-variable CAD problems, full `S_3`-orbit augmentation gives `6` times as many
instances (`arXiv:2307.06984`, Section 3.2). -/
theorem card_augmentCADDataset_three
    (D : Multiset (Finset (MvPolynomial (Fin 3) ℝ) × VariableOrdering 3)) :
    (augmentCADDataset D).card = 6 * D.card := by
  rw [card_augmentCADDataset]
  norm_num [Nat.factorial]

/-- Full `S_n`-orbit augmentation of any CAD dataset is perfectly balanced with every variable
ordering appearing exactly `D.card` times (`arXiv:2307.06984`, Section 3.2). -/
theorem classCount_augmentCADDataset {n : ℕ}
    (D : Multiset (Finset (MvPolynomial (Fin n) ℝ) × VariableOrdering n))
    (π : VariableOrdering n) :
    classCount (augmentCADDataset D) π = D.card :=
  classCount_augmentDataset (Equiv.Perm (Fin n)) renamePolySet (isSimplyTransitive_self _) D π

/-- Every instance in the full `S_n`-orbit augmentation of a dataset labelled with optimal CAD
variable orderings retains an optimal variable ordering without any additional CAD computation
(`arXiv:2307.06984`, Abstract & Section 3.2). -/
theorem isOptimalOrdering_augmentCADDataset {n : ℕ} {α : Type*} [LE α]
    (cost : Finset (MvPolynomial (Fin n) ℝ) → VariableOrdering n → α)
    (hcost : ∀ σ F π, cost (renamePolySet σ F) (σ * π) = cost F π)
    {D : Multiset (Finset (MvPolynomial (Fin n) ℝ) × VariableOrdering n)}
    (hD : ∀ p ∈ D, IsOptimalOrdering cost p.1 p.2) :
    ∀ q ∈ augmentCADDataset D, IsOptimalOrdering cost q.1 q.2 :=
  valid_augmentDataset (Equiv.Perm (Fin n)) renamePolySet (IsOptimalOrdering cost)
    (fun σ F π ↦ isOptimalOrdering_rename_iff cost hcost σ F π) hD

/-- Specialization of `isOptimalOrdering_augmentCADDataset` to minimum CAD cell counts
`minCADCells` built directly on `TauCeti.IsCAD`. -/
theorem isOptimalOrdering_minCADCells_augmentCADDataset {n : ℕ}
    {D : Multiset (Finset (MvPolynomial (Fin n) ℝ) × VariableOrdering n)}
    (hD : ∀ p ∈ D, IsOptimalOrdering minCADCells p.1 p.2) :
    ∀ q ∈ augmentCADDataset D, IsOptimalOrdering minCADCells q.1 q.2 :=
  isOptimalOrdering_augmentCADDataset minCADCells minCADCells_rename hD

/-- Sampling a uniform random permutation of `n` variables maps any CAD ordering label to the
uniform distribution over all `n!` orderings (`arXiv:2307.06984`, Section 3.1). -/
theorem uniformRandomRelabel_cadOrdering {n : ℕ} (π : VariableOrdering n) :
    (uniformOfFintype (Equiv.Perm (Fin n))).map (fun σ ↦ σ * π) =
      uniformOfFintype (VariableOrdering n) :=
  uniformRandomRelabel_label_dist (Equiv.Perm (Fin n)) (isSimplyTransitive_self _) π

/-! ### Commutative-operand augmentation for symbolic expressions (Section 5.3) -/

/-- Syntactic arithmetic expression trees over variables `σ` and scalar ring `R`, modelling
natural-text symbolic expressions (`arXiv:2307.06984`, Section 5.3, `main.tex:354`). -/
inductive SymExpr (σ R : Type*)
  | var (i : σ)
  | const (r : R)
  | add (e₁ e₂ : SymExpr σ R)
  | mul (e₁ e₂ : SymExpr σ R)
  | pow (e : SymExpr σ R) (k : ℕ)
  deriving DecidableEq

/-- Denotation of a symbolic expression tree as a multivariate polynomial. -/
noncomputable def SymExpr.toMvPolynomial {σ R : Type*} [CommSemiring R] :
    SymExpr σ R → MvPolynomial σ R
  | .var i => MvPolynomial.X i
  | .const r => MvPolynomial.C r
  | .add e₁ e₂ => e₁.toMvPolynomial + e₂.toMvPolynomial
  | .mul e₁ e₂ => e₁.toMvPolynomial * e₂.toMvPolynomial
  | .pow e k => e.toMvPolynomial ^ k

/-- Swaps the two operands of a root addition or multiplication (leaving other nodes fixed). -/
def SymExpr.swapRoot {σ R : Type*} : SymExpr σ R → SymExpr σ R
  | .add e₁ e₂ => .add e₂ e₁
  | .mul e₁ e₂ => .mul e₂ e₁
  | e => e

/-- Swapping operands at a root `+` or `*` preserves polynomial denotation. -/
theorem SymExpr.toMvPolynomial_swapRoot {σ R : Type*} [CommSemiring R] (e : SymExpr σ R) :
    e.swapRoot.toMvPolynomial = e.toMvPolynomial := by
  cases e with
  | var i => rfl
  | const r => rfl
  | add e₁ e₂ => exact add_comm _ _
  | mul e₁ e₂ => exact mul_comm _ _
  | pow e k => rfl

/-- Commutative-equivalence relation generated by operand swapping inside `+` and `*`
subexpressions (`arXiv:2307.06984`, Section 5.3). -/
inductive SymExpr.CommEquiv {σ R : Type*} : SymExpr σ R → SymExpr σ R → Prop
  | refl (e) : CommEquiv e e
  | symm {e₁ e₂} : CommEquiv e₁ e₂ → CommEquiv e₂ e₁
  | trans {e₁ e₂ e₃} : CommEquiv e₁ e₂ → CommEquiv e₂ e₃ → CommEquiv e₁ e₃
  | add_swap (e₁ e₂) : CommEquiv (.add e₁ e₂) (.add e₂ e₁)
  | mul_swap (e₁ e₂) : CommEquiv (.mul e₁ e₂) (.mul e₂ e₁)
  | add_congr {a₁ a₂ b₁ b₂} : CommEquiv a₁ a₂ → CommEquiv b₁ b₂ →
      CommEquiv (.add a₁ b₁) (.add a₂ b₂)
  | mul_congr {a₁ a₂ b₁ b₂} : CommEquiv a₁ a₂ → CommEquiv b₁ b₂ →
      CommEquiv (.mul a₁ b₁) (.mul a₂ b₂)
  | pow_congr {a₁ a₂} (k) : CommEquiv a₁ a₂ → CommEquiv (.pow a₁ k) (.pow a₂ k)

/-- Any sequence of commutative operand swaps inside an expression tree preserves its polynomial
denotation identically (`arXiv:2307.06984`, Section 5.3). -/
theorem SymExpr.CommEquiv.toMvPolynomial_eq {σ R : Type*} [CommSemiring R]
    {e₁ e₂ : SymExpr σ R} (h : CommEquiv e₁ e₂) :
    e₁.toMvPolynomial = e₂.toMvPolynomial := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_swap _ _ => exact add_comm _ _
  | mul_swap _ _ => exact mul_comm _ _
  | add_congr _ _ ih₁ ih₂ => simp [toMvPolynomial, ih₁, ih₂]
  | mul_congr _ _ ih₁ ih₂ => simp [toMvPolynomial, ih₁, ih₂]
  | pow_congr _ _ ih => simp [toMvPolynomial, ih]

end Papers.arxiv_2307_06984
