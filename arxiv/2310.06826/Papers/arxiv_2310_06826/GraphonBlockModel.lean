module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Equipartition
public import TauCeti.Combinatorics.Hypergraph.PairColor.Basic
public import TauCeti.Combinatorics.Hypergraph.PairColor.Density
public import TauCeti.Combinatorics.Hypergraph.PairColor.Energy
public import TauCeti.Combinatorics.Hypergraph.PairColor.Regular
public import TauCeti.Combinatorics.Hypergraph.PairColor.Regularization
public import TauCeti.Order.Partition.Finpartition
public import Papers.arxiv_2310_06826.Defs

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity
import Papers.arxiv_2310_06826.CriticalEdges

/-!
# Coarse-to-Fine Equipartition Refinement and Bad Coarse-Pair Bound

Finite combinatorial infrastructure for the finite-to-graphon direction of `Remark 6`
(`ECs_AP_cliques.tex`):

- `exists_equipartition_uniform_multiplicity` and `exists_uniform_subparts`: uniform fine-part
  multiplicity inside a coarse equipartition when `#Q.parts + 2 ≤ |V| / #Q.parts`, producing
  trimmed equal-size fine subsets `B' i x ⊆ B i x ⊆ A i` of common size `s`.
- `pairColorOfLabeling`, `IsBadFinePair`, `IsBadCoarsePair`, and `ncard_badCoarsePair_le`:
  pair-color embedding of an edge labeling and upper bound on bad coarse pairs from strong
  regularity (`S.irregularPairs` and `S.energy Q - S.energy P`).
-/

public section

namespace Papers.arxiv_2310_06826

open Finset TauCeti

/-! ### Uniform Coarse-to-Fine Equipartition Refinement and Trimmed Parts -/

/-- If `Q ≤ P` are equipartitions of `univ : Finset V` with `P.parts.Nonempty` and
`#Q.parts + 2 ≤ Fintype.card V / #Q.parts`, then every part of `P` refines into the exact same
number `q ≥ 1` of parts of `Q`, so `#Q.parts = #P.parts * q`. -/
theorem exists_equipartition_uniform_multiplicity {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Finpartition (univ : Finset V)} (hQP : Q ≤ P)
    (hP : P.IsEquipartition) (hQ : Q.IsEquipartition)
    (hPne : P.parts.Nonempty) (hs_ge : #Q.parts + 2 ≤ Fintype.card V / #Q.parts) :
    ∃ q : ℕ, 1 ≤ q ∧ #Q.parts = #P.parts * q ∧
      ∀ A : P.parts, #{B : Q.parts | Finpartition.refinementParent hQP B = A} = q := by
  classical
  let s : ℕ := Fintype.card V / #Q.parts
  let F : P.parts → Finset Q.parts := fun A ↦
    Finset.univ.filter fun B : Q.parts ↦ Finpartition.refinementParent hQP B = A
  have hB_bounds : ∀ B : Q.parts, s ≤ #B.1 ∧ #B.1 ≤ s + 1 := fun B ↦ by
    have h1 := hQ.average_le_card_part B.2
    have h2 := hQ.card_part_le_average_add_one B.2
    rw [Finset.card_univ] at h1 h2
    exact ⟨h1, h2⟩
  have hA_bounds : ∀ A : P.parts, #(F A) * s ≤ #A.1 ∧ #A.1 ≤ #(F A) * (s + 1) := fun A ↦ by
    have hsum : ∑ B ∈ F A, #B.1 = #A.1 := Finpartition.sum_card_filter_refinementParent_eq hQP A
    have hlo : ∑ _B ∈ F A, s ≤ ∑ B ∈ F A, #B.1 :=
      Finset.sum_le_sum fun B _ ↦ (hB_bounds B).1
    have hhi : ∑ B ∈ F A, #B.1 ≤ ∑ _B ∈ F A, (s + 1) :=
      Finset.sum_le_sum fun B _ ↦ (hB_bounds B).2
    rw [Finset.sum_const, smul_eq_mul] at hlo hhi
    exact ⟨hlo.trans_eq hsum, hsum ▸ hhi⟩
  have hF_le_k2 : ∀ A : P.parts, #(F A) ≤ #Q.parts := fun A ↦
    (Finset.card_le_univ (F A)).trans_eq (Fintype.card_coe Q.parts)
  have hconst : ∀ A₁ A₂ : P.parts, #(F A₁) = #(F A₂) := fun A₁ A₂ ↦ by
    by_contra hne
    suffices hlt : ∀ X Y : P.parts, #(F X) < #(F Y) → False by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt A₁ A₂ h
      · exact hlt A₂ A₁ h
    intro X Y hXY
    have h1 : #(F X) + 1 ≤ #(F Y) := hXY
    have hY_lo : (#(F X) + 1) * s ≤ #Y.1 :=
      (Nat.mul_le_mul_right s h1).trans (hA_bounds Y).1
    have hX_hi : #X.1 ≤ #(F X) * (s + 1) := (hA_bounds X).2
    have hP_lo : Fintype.card V / #P.parts ≤ #X.1 := by
      simpa [Finset.card_univ] using hP.average_le_card_part X.2
    have hP_hi : #Y.1 ≤ Fintype.card V / #P.parts + 1 := by
      simpa [Finset.card_univ] using hP.card_part_le_average_add_one Y.2
    have hFX : #(F X) ≤ #Q.parts := hF_le_k2 X
    rw [Nat.add_mul, one_mul] at hY_lo
    rw [Nat.mul_add, mul_one] at hX_hi
    have hs_pos : #Q.parts + 2 ≤ s := hs_ge
    omega
  obtain ⟨A₀, hA₀⟩ := hPne
  let q : ℕ := #(F ⟨A₀, hA₀⟩)
  have hFq : ∀ A : P.parts, #(F A) = q := fun A ↦ hconst A ⟨A₀, hA₀⟩
  have hsumQ : #Q.parts = #P.parts * q := by
    have hfib : Fintype.card Q.parts = ∑ A : P.parts, #(F A) := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := Finpartition.refinementParent hQP)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    simp_rw [hFq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hfib
    simpa [Fintype.card_coe] using hfib
  have hQpos : 0 < #Q.parts := (Finset.card_pos.mpr ⟨A₀, hA₀⟩).trans_le (Finpartition.card_mono hQP)
  have hqpos : 1 ≤ q := by
    by_contra hnot
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hsumQ
    omega
  exact ⟨q, hqpos, hsumQ, hFq⟩

/-- Indexing a coarse-to-fine pair of equipartitions `Q ≤ P` (`P.parts.Nonempty`,
`#Q.parts + 2 ≤ |V| / #Q.parts`) with balanced trimmed fine subsets `B' i x ⊆ B i x ⊆ A i` of
exact common cardinality `s = |V| / (#P.parts * q)`. -/
theorem exists_uniform_subparts {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Finpartition (univ : Finset V)} (hQP : Q ≤ P)
    (hP : P.IsEquipartition) (hQ : Q.IsEquipartition)
    (hPne : P.parts.Nonempty) (hs_ge : #Q.parts + 2 ≤ Fintype.card V / #Q.parts) :
    ∃ (k₁ q s : ℕ) (A : Fin k₁ → Finset V) (B B' : Fin k₁ → Fin q → Finset V),
      k₁ = #P.parts ∧ 1 ≤ k₁ ∧ 1 ≤ q ∧ #Q.parts = k₁ * q ∧
      s = Fintype.card V / (k₁ * q) ∧ 2 ≤ s ∧
      (∀ i : Fin k₁, A i ∈ P.parts) ∧
      (∀ i x, B i x ∈ Q.parts ∧ B i x ⊆ A i ∧ B' i x ⊆ B i x ∧ #(B' i x) = s) ∧
      (∀ i x, s ≤ #(B i x) ∧ #(B i x) ≤ s + 1) ∧
      (∀ i, #(A i) ≤ q * (s + 1)) ∧
      (∀ i x j y, (i, x) ≠ (j, y) → Disjoint (B i x) (B j y) ∧ Disjoint (B' i x) (B' j y)) ∧
      (k₁ * q * s ≤ Fintype.card V ∧ Fintype.card V ≤ k₁ * q * (s + 1)) ∧
      #((univ : Finset V) \
        ((univ : Finset (Fin k₁ × Fin q)).biUnion fun ix ↦ B' ix.1 ix.2)) ≤ k₁ * q := by
  classical
  obtain ⟨q, hq1, hQcard, hFq⟩ :=
    exists_equipartition_uniform_multiplicity hQP hP hQ hPne hs_ge
  let k₁ : ℕ := #P.parts
  let s : ℕ := Fintype.card V / (k₁ * q)
  have hk₁1 : 1 ≤ k₁ := Finset.card_pos.mpr hPne
  have hs_eq : s = Fintype.card V / #Q.parts := by simp [s, k₁, hQcard]
  have hs2 : 2 ≤ s := by omega
  have hex_eP : Nonempty (P.parts ≃ Fin k₁) :=
    ⟨Fintype.equivFinOfCardEq (Fintype.card_coe P.parts)⟩
  let eP : P.parts ≃ Fin k₁ := hex_eP.some
  have hex_eQ : ∀ i : Fin k₁,
      Nonempty ({B : Q.parts // Finpartition.refinementParent hQP B = eP.symm i} ≃ Fin q) :=
    fun i ↦ ⟨Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype]; exact hFq (eP.symm i))⟩
  let eQ : ∀ i : Fin k₁, {B : Q.parts // Finpartition.refinementParent hQP B = eP.symm i} ≃ Fin q :=
    fun i ↦ (hex_eQ i).some
  let A : Fin k₁ → Finset V := fun i ↦ (eP.symm i).1
  have hA_mem : ∀ i, A i ∈ P.parts := fun i ↦ (eP.symm i).2
  let B : Fin k₁ → Fin q → Finset V := fun i x ↦ ((eQ i).symm x).1.1
  have hB_mem : ∀ i x, B i x ∈ Q.parts := fun i x ↦ ((eQ i).symm x).1.2
  have hB_sub : ∀ i x, B i x ⊆ A i := fun i x ↦ by
    have hle := Finpartition.le_refinementParent hQP ((eQ i).symm x).1
    rw [((eQ i).symm x).2] at hle
    exact hle
  have hB_inj : Function.Injective (fun ix : Fin k₁ × Fin q ↦ B ix.1 ix.2) := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
    have hsub : ((eQ i₁).symm x₁).1 = ((eQ i₂).symm x₂).1 := Subtype.ext heq
    have hp1 : Finpartition.refinementParent hQP ((eQ i₁).symm x₁).1 = eP.symm i₁ :=
      ((eQ i₁).symm x₁).2
    have hp2 : Finpartition.refinementParent hQP ((eQ i₂).symm x₂).1 = eP.symm i₂ :=
      ((eQ i₂).symm x₂).2
    have hi : i₁ = i₂ := eP.symm.injective (hp1.symm.trans (congrArg _ hsub |>.trans hp2))
    subst hi
    exact Prod.ext rfl ((eQ i₁).symm.injective (Subtype.ext hsub))
  have hB_card : ∀ i x, s ≤ #(B i x) ∧ #(B i x) ≤ s + 1 := fun i x ↦ by
    have h1 := hQ.average_le_card_part (hB_mem i x)
    have h2 := hQ.card_part_le_average_add_one (hB_mem i x)
    rw [Finset.card_univ, ← hs_eq] at h1 h2
    exact ⟨h1, h2⟩
  have hB'_ex : ∀ i x, ∃ B'sub : Finset V, B'sub ⊆ B i x ∧ #B'sub = s := fun i x ↦
    Finset.exists_subset_card_eq (hB_card i x).1
  let B' : Fin k₁ → Fin q → Finset V := fun i x ↦ (hB'_ex i x).choose
  have hB'_sub : ∀ i x, B' i x ⊆ B i x := fun i x ↦ (hB'_ex i x).choose_spec.1
  have hB'_card : ∀ i x, #(B' i x) = s := fun i x ↦ (hB'_ex i x).choose_spec.2
  have hdisj : ∀ i x j y, (i, x) ≠ (j, y) → Disjoint (B i x) (B j y) ∧ Disjoint (B' i x) (B' j y) :=
    fun i x j y hne ↦ by
      have hd := Q.disjoint (hB_mem i x) (hB_mem j y) (fun heq ↦ hne (hB_inj heq))
      exact ⟨hd, hd.mono (hB'_sub i x) (hB'_sub j y)⟩
  have hA_card : ∀ i, #(A i) ≤ q * (s + 1) := fun i ↦ by
    have hpart : A i = (Finset.univ : Finset (Fin q)).biUnion (fun x ↦ B i x) := by
      rw [show A i = (eP.symm i).1 from rfl, ← Finpartition.biUnion_filter_refinementParent_eq hQP]
      ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨B₀, hB₀, hu⟩ ↦ ?_, fun ⟨x, hu⟩ ↦ ⟨((eQ i).symm x).1, ((eQ i).symm x).2, hu⟩⟩
      let b : {B : Q.parts // Finpartition.refinementParent hQP B = eP.symm i} := ⟨B₀, hB₀⟩
      exact ⟨eQ i b, by simpa [B] using hu⟩
    rw [hpart]
    calc #((Finset.univ : Finset (Fin q)).biUnion (fun x ↦ B i x))
        ≤ ∑ x : Fin q, #(B i x) := Finset.card_biUnion_le
      _ ≤ ∑ _x : Fin q, (s + 1) := Finset.sum_le_sum fun x _ ↦ (hB_card i x).2
      _ = q * (s + 1) := by simp [Finset.sum_const, smul_eq_mul]
  have hdiv_bounds : k₁ * q * s ≤ Fintype.card V ∧ Fintype.card V ≤ k₁ * q * (s + 1) := by
    have h1 : k₁ * q * s ≤ Fintype.card V := by
      dsimp [s]; exact Nat.mul_div_le _ _
    have h2 : Fintype.card V < k₁ * q * (s + 1) := by
      dsimp [s]; exact Nat.lt_mul_div_succ _ (Nat.mul_pos hk₁1 hq1)
    exact ⟨h1, h2.le⟩
  let unionB' : Finset V := (univ : Finset (Fin k₁ × Fin q)).biUnion fun ix ↦ B' ix.1 ix.2
  have hunionB'_card : #unionB' = k₁ * q * s := by
    rw [Finset.card_biUnion]
    · simp_rw [hB'_card, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
    · rintro ⟨i₁, x₁⟩ _ ⟨i₂, x₂⟩ _ hne
      exact (hdisj i₁ x₁ i₂ x₂ hne).2
  have hrem_card : #((univ : Finset V) \ unionB') ≤ k₁ * q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hunionB'_card]
    have hmul : k₁ * q * (s + 1) = k₁ * q * s + k₁ * q := by ring
    omega
  exact ⟨k₁, q, s, A, B, B', rfl, hk₁1, hq1, hQcard, rfl, hs2, hA_mem,
    fun i x ↦ ⟨hB_mem i x, hB_sub i x, hB'_sub i x, hB'_card i x⟩, hB_card, hA_card, hdisj,
    hdiv_bounds, hrem_card⟩

/-! ### Pair-Color System from Edge Labeling and Bad Coarse-Pair Bound -/

/-- Canonical `PairColorSystem (Fin m) (Fin N)` induced by an `m`-labeling `lam`. -/
def pairColorOfLabeling {m N : ℕ} (lam : VertexPair N → ℕ) (hlam : ∀ e, lam e < m) :
    PairColorSystem (Fin m) (Fin N) where
  color p := ⟨lam (mkVertexPair p.1.1 p.1.2 p.2), hlam _⟩
  rev := id
  rev_involutive _ := rfl
  color_rev p := by
    apply Fin.ext
    dsimp only [id_eq]
    rw [show mkVertexPair p.1.swap.1 p.1.swap.2 p.2.symm =
      mkVertexPair p.1.1 p.1.2 p.2 from by rw [mkVertexPair_symm]; rfl]

@[simp]
theorem pairColorOfLabeling_rev {m N : ℕ} (lam : VertexPair N → ℕ) (hlam : ∀ e, lam e < m)
    (c : Fin m) : (pairColorOfLabeling lam hlam).rev c = c := by rfl

@[simp]
theorem pairColorOfLabeling_colorOfPair_eq_some_iff {m N : ℕ} (lam : VertexPair N → ℕ)
    (hlam : ∀ e, lam e < m) {u v : Fin N} (c : Fin m) :
    (pairColorOfLabeling lam hlam).colorOfPair u v = some c ↔
      ∃ h : u ≠ v, lam (mkVertexPair u v h) = c.val := by
  rw [PairColorSystem.colorOfPair_eq_some_iff]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨h, congrArg Fin.val hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨h, Fin.ext hc⟩

/-- Fine pair `(u, v) ∈ Fin q × Fin q` inside `(A i, A j)` is bad if `(i, u) = (j, v)`,
`(B' i u, B' j v)` fails `2 * ε_f`-regularity, or some color `c` has density deviation
`> ζ_fine`. -/
def IsBadFinePair {m N k₁ q : ℕ} (S : PairColorSystem (Fin m) (Fin N))
    (A : Fin k₁ → Finset (Fin N)) (B' : Fin k₁ → Fin q → Finset (Fin N))
    (ε_f ζ_fine : ℝ) (i j : Fin k₁) (u v : Fin q) : Prop :=
  (i, u) = (j, v) ∨ ¬ S.IsRegularPair (2 * ε_f) (B' i u) (B' j v) ∨
    ∃ c : Fin m, ζ_fine <
      |(pairColorDensity S c (B' i u) (B' j v) : ℝ) - pairColorDensity S c (A i) (A j)|

/-- Coarse pair `(i, j)` is bad when more than `β * q^2` fine pairs `(u, v)` inside it are
bad. -/
def IsBadCoarsePair {m N k₁ q : ℕ} (S : PairColorSystem (Fin m) (Fin N))
    (A : Fin k₁ → Finset (Fin N)) (B' : Fin k₁ → Fin q → Finset (Fin N))
    (ε_f ζ_fine β : ℝ) (i j : Fin k₁) : Prop :=
  by classical exact β * (q : ℝ) ^ 2 <
    (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
      IsBadFinePair S A B' ε_f ζ_fine i j uv.1 uv.2) : ℝ)

theorem isBadFinePair_iff {m N k₁ q : ℕ} (S : PairColorSystem (Fin m) (Fin N))
    (A : Fin k₁ → Finset (Fin N)) (B' : Fin k₁ → Fin q → Finset (Fin N))
    (ε_f ζ_fine : ℝ) (i j : Fin k₁) (u v : Fin q) :
    IsBadFinePair S A B' ε_f ζ_fine i j u v ↔
      (i, u) = (j, v) ∨ ¬ S.IsRegularPair (2 * ε_f) (B' i u) (B' j v) ∨
        ∃ c : Fin m, ζ_fine <
          |(pairColorDensity S c (B' i u) (B' j v) : ℝ) - pairColorDensity S c (A i) (A j)| :=
  Iff.rfl

theorem card_badFinePair_le_of_not_isBadCoarsePair {m N k₁ q : ℕ}
    (S : PairColorSystem (Fin m) (Fin N)) (A : Fin k₁ → Finset (Fin N))
    (B' : Fin k₁ → Fin q → Finset (Fin N)) (ε_f ζ_fine β : ℝ) {i j : Fin k₁}
    (h : ¬ IsBadCoarsePair S A B' ε_f ζ_fine β i j)
    [DecidablePred fun uv : Fin q × Fin q ↦ IsBadFinePair S A B' ε_f ζ_fine i j uv.1 uv.2] :
    (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
      IsBadFinePair S A B' ε_f ζ_fine i j uv.1 uv.2) : ℝ) ≤ β * (q : ℝ) ^ 2 := by
  convert not_lt.mp h

theorem isBadFinePair_comm {m N k₁ q : ℕ} (S : PairColorSystem (Fin m) (Fin N))
    (hrev : ∀ c, S.rev c = c) (A : Fin k₁ → Finset (Fin N))
    (B' : Fin k₁ → Fin q → Finset (Fin N)) (ε_f ζ_fine : ℝ)
    (i j : Fin k₁) (u v : Fin q) :
    IsBadFinePair S A B' ε_f ζ_fine j i v u ↔ IsBadFinePair S A B' ε_f ζ_fine i j u v := by
  have h1 : (j, v) = (i, u) ↔ (i, u) = (j, v) := eq_comm
  have h2 : ¬ S.IsRegularPair (2 * ε_f) (B' j v) (B' i u) ↔
      ¬ S.IsRegularPair (2 * ε_f) (B' i u) (B' j v) := by
    rw [S.isRegularPair_comm]
  have h3 : (∃ c : Fin m, ζ_fine <
      |(pairColorDensity S c (B' j v) (B' i u) : ℝ) - pairColorDensity S c (A j) (A i)|) ↔
      (∃ c : Fin m, ζ_fine <
      |(pairColorDensity S c (B' i u) (B' j v) : ℝ) - pairColorDensity S c (A i) (A j)|) := by
    refine exists_congr fun c ↦ ?_
    have hd1 : pairColorDensity S c (B' j v) (B' i u) = pairColorDensity S c (B' i u) (B' j v) :=
      by simpa [hrev c] using (pairColorDensity_swap S c (B' i u) (B' j v))
    have hd2 : pairColorDensity S c (A j) (A i) = pairColorDensity S c (A i) (A j) := by
      simpa [hrev c] using (pairColorDensity_swap S c (A i) (A j))
    rw [hd1, hd2]
  simp only [IsBadFinePair, h1, h2, h3]

theorem isBadCoarsePair_comm {m N k₁ q : ℕ} (S : PairColorSystem (Fin m) (Fin N))
    (hrev : ∀ c, S.rev c = c) (A : Fin k₁ → Finset (Fin N))
    (B' : Fin k₁ → Fin q → Finset (Fin N)) (ε_f ζ_fine β : ℝ) (i j : Fin k₁) :
    IsBadCoarsePair S A B' ε_f ζ_fine β j i ↔ IsBadCoarsePair S A B' ε_f ζ_fine β i j := by
  classical
  dsimp only [IsBadCoarsePair]
  have hcard : #((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
      IsBadFinePair S A B' ε_f ζ_fine j i uv.1 uv.2) =
      #((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
      IsBadFinePair S A B' ε_f ζ_fine i j uv.1 uv.2) := by
    refine Finset.card_bij (fun uv _ ↦ uv.swap) (fun uv huv ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun uv huv ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact (isBadFinePair_comm S hrev A B' ε_f ζ_fine i j uv.2 uv.1).mp huv
    · refine ⟨uv.swap, ?_, Prod.swap_swap uv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact (isBadFinePair_comm S hrev A B' ε_f ζ_fine i j uv.1 uv.2).mpr huv
  rw [hcard]

/-- Bounding the count of bad coarse pairs `(i, j)` via strong regularity (`S.irregularPairs` and
`S.energy Q - S.energy P`). -/
theorem ncard_badCoarsePair_le {m N k₁ q s : ℕ}
    (S : PairColorSystem (Fin m) (Fin N)) {P Q : Finpartition (univ : Finset (Fin N))}
    (hQP : Q ≤ P) (hk₁ : 1 ≤ k₁) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hN_le : N ≤ 2 * (k₁ * q * s))
    (A : Fin k₁ → Finset (Fin N)) (B B' : Fin k₁ → Fin q → Finset (Fin N))
    (hA : ∀ i, A i ∈ P.parts) (hB : ∀ i x, B i x ∈ Q.parts ∧ B i x ⊆ A i)
    (hB'_sub : ∀ i x, B' i x ⊆ B i x) (hB'_card : ∀ i x, #(B' i x) = s)
    (hB_card : ∀ i x, s ≤ #(B i x) ∧ #(B i x) ≤ s + 1)
    (hdisj : ∀ i x j y, (i, x) ≠ (j, y) → Disjoint (B i x) (B j y))
    {ε_f ζ η_energy β : ℝ} (hε_f : 0 < ε_f) (hε_f_half : ε_f ≤ 1 / 2)
    (hζ : 0 < ζ) (hβ : 0 < β)
    (hirreg : (∑ AB ∈ S.irregularPairs ε_f Q, (#AB.1 * #AB.2 : ℝ)) ≤ ε_f * (N : ℝ) ^ 2)
    (henergy : S.energy Q - S.energy P ≤ η_energy) :
    ({ij : Fin k₁ × Fin k₁ | IsBadCoarsePair S A B' ε_f (ζ + ε_f) β ij.1 ij.2}.ncard : ℝ) ≤
      ((1 / ((k₁ : ℝ) * (q : ℝ)) + 4 * ε_f + 4 * η_energy / ζ ^ 2) / β) * (k₁ : ℝ) ^ 2 := by
  classical
  let AllQuad : Finset ((Fin k₁ × Fin k₁) × (Fin q × Fin q)) := Finset.univ
  let BadQuad : Finset ((Fin k₁ × Fin k₁) × (Fin q × Fin q)) :=
    AllQuad.filter fun qd ↦ IsBadFinePair S A B' ε_f (ζ + ε_f) qd.1.1 qd.1.2 qd.2.1 qd.2.2
  let DiagQuad : Finset ((Fin k₁ × Fin k₁) × (Fin q × Fin q)) :=
    AllQuad.filter fun qd ↦ (qd.1.1, qd.2.1) = (qd.1.2, qd.2.2)
  let IrregQuad : Finset ((Fin k₁ × Fin k₁) × (Fin q × Fin q)) :=
    AllQuad.filter fun qd ↦ (qd.1.1, qd.2.1) ≠ (qd.1.2, qd.2.2) ∧
      ¬ S.IsRegularPair ε_f (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2)
  let DensQuad : Finset ((Fin k₁ × Fin k₁) × (Fin q × Fin q)) :=
    AllQuad.filter fun qd ↦ (qd.1.1, qd.2.1) ≠ (qd.1.2, qd.2.2) ∧
      S.IsRegularPair ε_f (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2) ∧
      ∃ c : Fin m, ζ < |(pairColorDensity S c (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2) : ℝ) -
        pairColorDensity S c (A qd.1.1) (A qd.1.2)|
  have hB'_ge_half : ∀ i x, (1 / 2 : ℝ) * #(B i x) ≤ #(B' i x) := fun i x ↦ by
    have h1 := (hB_card i x).2
    have h2 := hB'_card i x
    have h3 : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have h4 : (#(B i x) : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast h1
    rw [h2]; linarith
  have hsub_quad : BadQuad ⊆ DiagQuad ∪ IrregQuad ∪ DensQuad := by
    intro qd hqd
    have hbad : IsBadFinePair S A B' ε_f (ζ + ε_f) qd.1.1 qd.1.2 qd.2.1 qd.2.2 :=
      (Finset.mem_filter.mp hqd).2
    by_cases hdiag : (qd.1.1, qd.2.1) = (qd.1.2, qd.2.2)
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag⟩))))
    by_cases hreg : S.IsRegularPair ε_f (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2)
    · have hreg2 : S.IsRegularPair (2 * ε_f) (B' qd.1.1 qd.2.1) (B' qd.1.2 qd.2.2) := by
        have hsub := hreg.of_subset (hB'_sub qd.1.1 qd.2.1) (hB'_sub qd.1.2 qd.2.2)
          (by norm_num : (0 : ℝ) < 1 / 2)
          (hB'_ge_half qd.1.1 qd.2.1) (hB'_ge_half qd.1.2 qd.2.2)
        have hmax : max (2 * ε_f) (ε_f / (1 / 2)) = 2 * ε_f := by
          rw [show ε_f / (1 / 2) = 2 * ε_f by ring, max_self]
        rwa [hmax] at hsub
      rcases hbad with h | h | ⟨c, hc⟩
      · exact (hdiag h).elim
      · exact (h hreg2).elim
      · have hreg_sub : |(pairColorDensity S c (B' qd.1.1 qd.2.1) (B' qd.1.2 qd.2.2) : ℝ) -
            pairColorDensity S c (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2)| ≤ ε_f :=
          PairColorSystem.isRegularPair_iff.mp hreg c
            (B' qd.1.1 qd.2.1) (hB'_sub _ _) (B' qd.1.2 qd.2.2) (hB'_sub _ _)
            (le_trans (by gcongr) (hB'_ge_half _ _))
            (le_trans (by gcongr) (hB'_ge_half _ _))
        have htri : |(pairColorDensity S c (B' qd.1.1 qd.2.1) (B' qd.1.2 qd.2.2) : ℝ) -
            pairColorDensity S c (A qd.1.1) (A qd.1.2)| ≤
            |(pairColorDensity S c (B' qd.1.1 qd.2.1) (B' qd.1.2 qd.2.2) : ℝ) -
              pairColorDensity S c (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2)| +
            |(pairColorDensity S c (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2) : ℝ) -
              pairColorDensity S c (A qd.1.1) (A qd.1.2)| := abs_sub_le _ _ _
        have hζc : ζ < |(pairColorDensity S c (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2) : ℝ) -
            pairColorDensity S c (A qd.1.1) (A qd.1.2)| := by linarith
        exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hdiag, hreg, c, hζc⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag, hreg⟩))))
  have hDiag_card : DiagQuad.card ≤ k₁ * q := by
    have hinj : Finset.card DiagQuad ≤ Fintype.card (Fin k₁ × Fin q) := by
      refine Finset.card_le_card_of_injOn (fun qd ↦ (qd.1.1, qd.2.1))
        (fun _ _ ↦ Finset.mem_univ _) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
      dsimp only at heq
      have h1 := (Finset.mem_filter.mp hq₁).2
      have h2 := (Finset.mem_filter.mp hq₂).2
      have heq2 : (q₁.1.2, q₁.2.2) = (q₂.1.2, q₂.2.2) := h1.symm.trans (heq.trans h2)
      obtain ⟨hi1, hu1⟩ := Prod.mk.inj heq
      obtain ⟨hi2, hu2⟩ := Prod.mk.inj heq2
      exact Prod.ext (Prod.ext hi1 hi2) (Prod.ext hu1 hu2)
    simpa [Fintype.card_prod, Fintype.card_fin] using hinj
  have hIrreg_card : (IrregQuad.card : ℝ) ≤ 4 * ε_f * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
    have hs_pos : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
    have hcard_mul : (IrregQuad.card : ℝ) * (s : ℝ) ^ 2 ≤
        ∑ AB ∈ S.irregularPairs ε_f Q, (#AB.1 * #AB.2 : ℝ) := by
      let f : ((Fin k₁ × Fin k₁) × (Fin q × Fin q)) → Finset (Fin N) × Finset (Fin N) :=
        fun qd ↦ (B qd.1.1 qd.2.1, B qd.1.2 qd.2.2)
      have hf_mem : ∀ qd ∈ IrregQuad, f qd ∈ S.irregularPairs ε_f Q := fun qd hqd ↦ by
        obtain ⟨_, hne, hnotreg⟩ := Finset.mem_filter.mp hqd
        rw [PairColorSystem.mem_irregularPairs]
        refine ⟨(hB _ _).1, (hB _ _).1, ?_, hnotreg⟩
        intro heq
        dsimp only [f] at heq
        have hdis := hdisj _ _ _ _ hne
        rw [heq, Finset.disjoint_self_iff_empty] at hdis
        have hcard0 : #(B qd.1.2 qd.2.2) = 0 := by rw [hdis, Finset.card_empty]
        have hle := (hB_card qd.1.2 qd.2.2).1
        omega
      have hf_inj : Set.InjOn f ↑IrregQuad := fun q₁ _ q₂ _ heq ↦ by
        dsimp only [f] at heq
        have hB1 : B q₁.1.1 q₁.2.1 = B q₂.1.1 q₂.2.1 := congrArg Prod.fst heq
        have hB2 : B q₁.1.2 q₁.2.2 = B q₂.1.2 q₂.2.2 := congrArg Prod.snd heq
        have hp1 : (q₁.1.1, q₁.2.1) = (q₂.1.1, q₂.2.1) := by
          by_contra hne
          have hdis := hdisj _ _ _ _ hne
          rw [hB1, Finset.disjoint_self_iff_empty] at hdis
          have hcard0 : #(B q₂.1.1 q₂.2.1) = 0 := by rw [hdis, Finset.card_empty]
          have hle := (hB_card q₂.1.1 q₂.2.1).1
          omega
        have hp2 : (q₁.1.2, q₁.2.2) = (q₂.1.2, q₂.2.2) := by
          by_contra hne
          have hdis := hdisj _ _ _ _ hne
          rw [hB2, Finset.disjoint_self_iff_empty] at hdis
          have hcard0 : #(B q₂.1.2 q₂.2.2) = 0 := by rw [hdis, Finset.card_empty]
          have hle := (hB_card q₂.1.2 q₂.2.2).1
          omega
        rw [Prod.ext_iff] at hp1 hp2
        exact Prod.ext (Prod.ext hp1.1 hp2.1) (Prod.ext hp1.2 hp2.2)
      have h1 : (IrregQuad.card : ℝ) * (s : ℝ) ^ 2 = ∑ _qd ∈ IrregQuad, (s : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ _qd ∈ IrregQuad, (s : ℝ) ^ 2 ≤
          ∑ qd ∈ IrregQuad, (#(B qd.1.1 qd.2.1) * #(B qd.1.2 qd.2.2) : ℝ) := by
        refine Finset.sum_le_sum fun qd _ ↦ ?_
        have ha : (s : ℝ) ≤ #(B qd.1.1 qd.2.1) := by exact_mod_cast (hB_card _ _).1
        have hb : (s : ℝ) ≤ #(B qd.1.2 qd.2.2) := by exact_mod_cast (hB_card _ _).1
        nlinarith [show (0 : ℝ) ≤ s by positivity]
      have h3 : ∑ qd ∈ IrregQuad, (#(B qd.1.1 qd.2.1) * #(B qd.1.2 qd.2.2) : ℝ) ≤
          ∑ AB ∈ S.irregularPairs ε_f Q, (#AB.1 * #AB.2 : ℝ) := by
        have hEq : ∑ qd ∈ IrregQuad, (#((f qd).1) * #((f qd).2) : ℝ) =
            ∑ AB ∈ IrregQuad.image f, (#AB.1 * #AB.2 : ℝ) :=
          (Finset.sum_image (f := fun AB : Finset (Fin N) × Finset (Fin N) ↦
            (#AB.1 * #AB.2 : ℝ)) fun a ha b hb hab ↦ hf_inj ha hb hab).symm
        change ∑ qd ∈ IrregQuad, (#((f qd).1) * #((f qd).2) : ℝ) ≤ _
        rw [hEq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_mem)
          fun _ _ _ ↦ by positivity
      calc (IrregQuad.card : ℝ) * (s : ℝ) ^ 2
          = ∑ _qd ∈ IrregQuad, (s : ℝ) ^ 2 := h1
        _ ≤ ∑ AB ∈ S.irregularPairs ε_f Q, (#AB.1 * #AB.2 : ℝ) := h2.trans h3
    have hN2 : (N : ℝ) ^ 2 ≤ 4 * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ≤ 2 * (k₁ : ℝ) * (q : ℝ) * (s : ℝ) := by
        exact_mod_cast (by linarith [hN_le] : N ≤ 2 * k₁ * q * s)
      nlinarith [show (0 : ℝ) ≤ N by positivity]
    have hmul : (IrregQuad.card : ℝ) * (s : ℝ) ^ 2 ≤
        (4 * ε_f * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2) * (s : ℝ) ^ 2 := by
      have h4 : ε_f * (N : ℝ) ^ 2 ≤ (4 * ε_f * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2) * (s : ℝ) ^ 2 := by
        have : (4 * ε_f * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2) * (s : ℝ) ^ 2 =
            ε_f * (4 * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hN2 hε_f.le
      exact hcard_mul.trans (hirreg.trans h4)
    exact le_of_mul_le_mul_right hmul hs_pos
  have hDens_card : (DensQuad.card : ℝ) ≤
      (4 * η_energy / ζ ^ 2) * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
    have hη_nn : 0 ≤ η_energy := (sub_nonneg.mpr (S.energy_mono_of_refines hQP)).trans henergy
    by_cases hDens_empty : DensQuad = ∅
    · rw [hDens_empty, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨qd₀, hqd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hDens_empty
    have hne₀ := (Finset.mem_filter.mp hqd₀).2.1
    have hbox_disj : Set.PairwiseDisjoint (↑DensQuad : Set ((Fin k₁ × Fin k₁) × (Fin q × Fin q)))
        (fun qd ↦ B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2) := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro uv huv₁ huv₂
      obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp huv₁
      obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp huv₂
      have hp1 : (q₁.1.1, q₁.2.1) = (q₂.1.1, q₂.2.1) := by
        by_contra hne'
        exact (Finset.disjoint_left.mp (hdisj _ _ _ _ hne') hu₁) hu₂
      have hp2 : (q₁.1.2, q₁.2.2) = (q₂.1.2, q₂.2.2) := by
        by_contra hne'
        exact (Finset.disjoint_left.mp (hdisj _ _ _ _ hne') hv₁) hv₂
      rw [Prod.ext_iff] at hp1 hp2
      exact hne (Prod.ext (Prod.ext hp1.1 hp2.1) (Prod.ext hp1.2 hp2.2))
    have hbox_sub : DensQuad.biUnion (fun qd ↦ B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2) ⊆
        (univ : Finset (Fin N)).offDiag := by
      intro uv huv
      obtain ⟨qd, hqd, huvB⟩ := Finset.mem_biUnion.mp huv
      obtain ⟨huB, hvB⟩ := Finset.mem_product.mp huvB
      have hne_ix := (Finset.mem_filter.mp hqd).2.1
      have hne_uv : uv.1 ≠ uv.2 := by
        intro heq
        exact Finset.disjoint_left.mp (hdisj _ _ _ _ hne_ix) huB (heq ▸ hvB)
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne_uv⟩
    have hterm_ge : ∀ qd ∈ DensQuad, (s : ℝ) ^ 2 * ζ ^ 2 ≤
        ∑ uv ∈ B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2,
          ∑ c : Fin m, ((pairColorDensity S c (Q.part uv.1) (Q.part uv.2) : ℝ) -
            pairColorDensity S c (P.part uv.1) (P.part uv.2)) ^ 2 := fun qd hqd ↦ by
      obtain ⟨_, hne_ix, _, c₀, hc₀⟩ := Finset.mem_filter.mp hqd
      have hconst_uv : ∀ uv ∈ B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2,
          Q.part uv.1 = B qd.1.1 qd.2.1 ∧ Q.part uv.2 = B qd.1.2 qd.2.2 ∧
          P.part uv.1 = A qd.1.1 ∧ P.part uv.2 = A qd.1.2 := fun uv huv ↦ by
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        have huU : uv.1 ∈ (univ : Finset (Fin N)) := Finset.mem_univ _
        have hvU : uv.2 ∈ (univ : Finset (Fin N)) := Finset.mem_univ _
        have hQ1 : Q.part uv.1 = B qd.1.1 qd.2.1 :=
          Q.eq_of_mem_parts (Q.part_mem.mpr huU) (hB _ _).1 (Q.mem_part_self.mpr huU) hu
        have hQ2 : Q.part uv.2 = B qd.1.2 qd.2.2 :=
          Q.eq_of_mem_parts (Q.part_mem.mpr hvU) (hB _ _).1 (Q.mem_part_self.mpr hvU) hv
        have hP1 : P.part uv.1 = A qd.1.1 :=
          P.eq_of_mem_parts (P.part_mem.mpr huU) (hA _) (P.mem_part_self.mpr huU) ((hB _ _).2 hu)
        have hP2 : P.part uv.2 = A qd.1.2 :=
          P.eq_of_mem_parts (P.part_mem.mpr hvU) (hA _) (P.mem_part_self.mpr hvU) ((hB _ _).2 hv)
        exact ⟨hQ1, hQ2, hP1, hP2⟩
      have habs : |ζ| ≤ |(pairColorDensity S c₀ (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2) : ℝ) -
          pairColorDensity S c₀ (A qd.1.1) (A qd.1.2)| := by
        rw [abs_of_pos hζ]; exact hc₀.le
      have hsq_ge : ζ ^ 2 ≤
          ((pairColorDensity S c₀ (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2) : ℝ) -
            pairColorDensity S c₀ (A qd.1.1) (A qd.1.2)) ^ 2 := by
        calc ζ ^ 2 = |ζ| ^ 2 := (sq_abs ζ).symm
          _ ≤ |(pairColorDensity S c₀ (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2) : ℝ) -
              pairColorDensity S c₀ (A qd.1.1) (A qd.1.2)| ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg ζ) habs 2
          _ = ((pairColorDensity S c₀ (B qd.1.1 qd.2.1) (B qd.1.2 qd.2.2) : ℝ) -
              pairColorDensity S c₀ (A qd.1.1) (A qd.1.2)) ^ 2 := sq_abs _
      have hcard_prod : (s : ℝ) ^ 2 ≤ (#(B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2) : ℝ) := by
        rw [Finset.card_product, Nat.cast_mul]
        have ha : (s : ℝ) ≤ #(B qd.1.1 qd.2.1) := by exact_mod_cast (hB_card _ _).1
        have hb : (s : ℝ) ≤ #(B qd.1.2 qd.2.2) := by exact_mod_cast (hB_card _ _).1
        nlinarith [show (0 : ℝ) ≤ s by positivity]
      calc (s : ℝ) ^ 2 * ζ ^ 2
          ≤ (#(B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2) : ℝ) * ζ ^ 2 := by gcongr
        _ = ∑ _uv ∈ B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2, ζ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ uv ∈ B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2,
              ∑ c : Fin m, ((pairColorDensity S c (Q.part uv.1) (Q.part uv.2) : ℝ) -
                pairColorDensity S c (P.part uv.1) (P.part uv.2)) ^ 2 := by
            refine Finset.sum_le_sum fun uv huv ↦ ?_
            obtain ⟨hQ1, hQ2, hP1, hP2⟩ := hconst_uv uv huv
            refine hsq_ge.trans ?_
            rw [← hQ1, ← hQ2, ← hP1, ← hP2]
            exact Finset.single_le_sum (f := fun c : Fin m ↦
              ((pairColorDensity S c (Q.part uv.1) (Q.part uv.2) : ℝ) -
                pairColorDensity S c (P.part uv.1) (P.part uv.2)) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c₀)
    have hsum_all : (DensQuad.card : ℝ) * ((s : ℝ) ^ 2 * ζ ^ 2) ≤
        ∑ uv ∈ (univ : Finset (Fin N)).offDiag,
          ∑ c : Fin m, ((pairColorDensity S c (Q.part uv.1) (Q.part uv.2) : ℝ) -
            pairColorDensity S c (P.part uv.1) (P.part uv.2)) ^ 2 := by
      have h1 : (DensQuad.card : ℝ) * ((s : ℝ) ^ 2 * ζ ^ 2) =
          ∑ _qd ∈ DensQuad, (s : ℝ) ^ 2 * ζ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 := Finset.sum_le_sum hterm_ge
      have h3 : ∑ qd ∈ DensQuad, ∑ uv ∈ B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2,
          ∑ c : Fin m, ((pairColorDensity S c (Q.part uv.1) (Q.part uv.2) : ℝ) -
            pairColorDensity S c (P.part uv.1) (P.part uv.2)) ^ 2 =
          ∑ uv ∈ DensQuad.biUnion (fun qd ↦ B qd.1.1 qd.2.1 ×ˢ B qd.1.2 qd.2.2),
            ∑ c : Fin m, ((pairColorDensity S c (Q.part uv.1) (Q.part uv.2) : ℝ) -
              pairColorDensity S c (P.part uv.1) (P.part uv.2)) ^ 2 :=
        (Finset.sum_biUnion hbox_disj).symm
      have h4 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun uv : Fin N × Fin N ↦ ∑ c : Fin m,
          ((pairColorDensity S c (Q.part uv.1) (Q.part uv.2) : ℝ) -
            pairColorDensity S c (P.part uv.1) (P.part uv.2)) ^ 2)
        hbox_sub (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact h1.trans_le (h2.trans (h3.symm ▸ h4))
    have henergy_eq := PairColorSystem.sum_sq_pairColorDensity_sub_div_eq_energy_sub (S := S) hQP
    have hN_ge2 : 2 ≤ N := by
      have hdis₀ := hdisj _ _ _ _ hne₀
      have hun_le : #(B qd₀.1.1 qd₀.2.1 ∪ B qd₀.1.2 qd₀.2.2) ≤ N :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      rw [Finset.card_union_of_disjoint hdis₀] at hun_le
      have h1 := (hB_card qd₀.1.1 qd₀.2.1).1
      have h2 := (hB_card qd₀.1.2 qd₀.2.2).1
      omega
    have hoff_pos : (0 : ℝ) < #((univ : Finset (Fin N)).offDiag) := by
      have hpos_off : 0 < #((univ : Finset (Fin N)).offDiag) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        have hmul : N < N * N := by nlinarith [hN_ge2]
        omega
      exact Nat.cast_pos.mpr hpos_off
    have henergy_mul : ∑ uv ∈ (univ : Finset (Fin N)).offDiag,
        ∑ c : Fin m, ((pairColorDensity S c (Q.part uv.1) (Q.part uv.2) : ℝ) -
          pairColorDensity S c (P.part uv.1) (P.part uv.2)) ^ 2 ≤
        η_energy * (N : ℝ) ^ 2 := by
      rw [div_eq_iff hoff_pos.ne'] at henergy_eq
      have hoff_le : (#((univ : Finset (Fin N)).offDiag) : ℝ) ≤ (N : ℝ) ^ 2 := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        have hle : N * N - N ≤ N * N := Nat.sub_le _ _
        exact_mod_cast hle.trans_eq (sq N).symm
      have hnn : 0 ≤ S.energy Q - S.energy P :=
        sub_nonneg.mpr (S.energy_mono_of_refines hQP)
      nlinarith
    have hN2 : (N : ℝ) ^ 2 ≤ 4 * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ≤ 2 * (k₁ : ℝ) * (q : ℝ) * (s : ℝ) := by
        exact_mod_cast (by linarith [hN_le] : N ≤ 2 * k₁ * q * s)
      nlinarith [show (0 : ℝ) ≤ N by positivity]
    have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 * ζ ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hs2_pos
    calc (DensQuad.card : ℝ) * ((s : ℝ) ^ 2 * ζ ^ 2)
        ≤ η_energy * (N : ℝ) ^ 2 := hsum_all.trans henergy_mul
      _ ≤ η_energy * (4 * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hN2 hη_nn
      _ = ((4 * η_energy / ζ ^ 2) * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2) * ((s : ℝ) ^ 2 * ζ ^ 2) := by
          field_simp
  have hBad_card : (BadQuad.card : ℝ) ≤
      (1 / ((k₁ : ℝ) * (q : ℝ)) + 4 * ε_f + 4 * η_energy / ζ ^ 2) *
        (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
    have hle : (BadQuad.card : ℝ) ≤
        (DiagQuad.card : ℝ) + (IrregQuad.card : ℝ) + (DensQuad.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_quad).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hDiagR : (DiagQuad.card : ℝ) ≤
        (1 / ((k₁ : ℝ) * (q : ℝ))) * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
      have hkpos : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
      have hd : (DiagQuad.card : ℝ) ≤ (k₁ : ℝ) * (q : ℝ) := by exact_mod_cast hDiag_card
      calc (DiagQuad.card : ℝ) ≤ (k₁ : ℝ) * (q : ℝ) := hd
        _ = (1 / ((k₁ : ℝ) * (q : ℝ))) * (k₁ : ℝ) ^ 2 * (q : ℝ) ^ 2 := by field_simp
    linarith
  let BadCoarse := (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter fun ij ↦
    IsBadCoarsePair S A B' ε_f (ζ + ε_f) β ij.1 ij.2
  have hncard_eq : {ij : Fin k₁ × Fin k₁ |
      IsBadCoarsePair S A B' ε_f (ζ + ε_f) β ij.1 ij.2}.ncard = BadCoarse.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext ij; simp [BadCoarse]
  rw [hncard_eq]
  have hlower : (BadCoarse.card : ℝ) * (β * (q : ℝ) ^ 2) ≤ (BadQuad.card : ℝ) := by
    have hfib : (BadQuad.card : ℝ) = ∑ ij : Fin k₁ × Fin k₁,
        (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
          IsBadFinePair S A B' ε_f (ζ + ε_f) ij.1 ij.2 uv.1 uv.2) : ℝ) := by
      have hnat : BadQuad.card = ∑ ij : Fin k₁ × Fin k₁,
          ((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
            IsBadFinePair S A B' ε_f (ζ + ε_f) ij.1 ij.2 uv.1 uv.2).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (s := BadQuad) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        refine Finset.card_bij (fun qd _ ↦ qd.2) (fun qd hqd ↦ ?_)
          (fun q₁ h₁ q₂ h₂ heq ↦ ?_) (fun uv huv ↦ ?_)
        · obtain ⟨hqd1, hqd2⟩ := Finset.mem_filter.mp hqd
          have hbad := (Finset.mem_filter.mp hqd1).2
          have h1 : qd.1.1 = ij.1 := congrArg Prod.fst hqd2
          have h2 : qd.1.2 = ij.2 := congrArg Prod.snd hqd2
          rw [h1, h2] at hbad
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
        · have e1 := (Finset.mem_filter.mp h₁).2
          have e2 := (Finset.mem_filter.mp h₂).2
          exact Prod.ext (e1.trans e2.symm) heq
        · refine ⟨(ij, uv), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp huv).2⟩, rfl⟩, rfl⟩
      exact_mod_cast hnat
    rw [hfib]
    have h1 : (BadCoarse.card : ℝ) * (β * (q : ℝ) ^ 2) = ∑ _ij ∈ BadCoarse, (β * (q : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ _ij ∈ BadCoarse, (β * (q : ℝ) ^ 2) ≤
        ∑ ij ∈ BadCoarse, (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
          IsBadFinePair S A B' ε_f (ζ + ε_f) ij.1 ij.2 uv.1 uv.2) : ℝ) :=
      Finset.sum_le_sum fun ij hij ↦ (Finset.mem_filter.mp hij).2.le
    have h3 : ∑ ij ∈ BadCoarse, (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
          IsBadFinePair S A B' ε_f (ζ + ε_f) ij.1 ij.2 uv.1 uv.2) : ℝ) ≤
        ∑ ij : Fin k₁ × Fin k₁, (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
          IsBadFinePair S A B' ε_f (ζ + ε_f) ij.1 ij.2 uv.1 uv.2) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    calc (BadCoarse.card : ℝ) * (β * (q : ℝ) ^ 2)
        = ∑ _ij ∈ BadCoarse, (β * (q : ℝ) ^ 2) := h1
      _ ≤ ∑ ij : Fin k₁ × Fin k₁, (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
            IsBadFinePair S A B' ε_f (ζ + ε_f) ij.1 ij.2 uv.1 uv.2) : ℝ) := h2.trans h3
  have hbq_pos : (0 : ℝ) < β * (q : ℝ) ^ 2 := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  refine le_of_mul_le_mul_right (hlower.trans (hBad_card.trans_eq ?_)) hbq_pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  field_simp

end Papers.arxiv_2310_06826
