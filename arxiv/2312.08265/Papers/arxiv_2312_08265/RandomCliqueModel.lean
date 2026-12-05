module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, and Sam Spiro, "Clique Supersaturation",
arXiv:2312.08265 (2023), https://arxiv.org/abs/2312.08265, published in SIAM J. Discrete Math.
(2025), DOI https://doi.org/10.1137/24m1642172. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2312_08265.Defs
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Uniform Random Clique Model and Clique Count Concentration (`arXiv:2312.08265`)

This module defines the uniform random clique graph model $G_{u, m, n}$ of
Dubroff–Gunby–Narayanan–Spiro, *Clique Supersaturation*
(`Temp_Clique_Supersaturation.tex`, `arXiv:2312.08265`,
SIAM J. Discrete Math. 2025), Subsection 3.1, and proves the lower-tail
concentration bound for $r$-clique counts, isolated inside
`namespace Papers.arxiv_2312_08265`.

## Main declarations

- Random clique model: `randomCliqueProb`, `CliqueSampleSpace`,
  `randomCliqueMeasure`, `randomCliqueGraph`, `randomCliqueGraph_adj`.
- Binomial & counting helpers: `randomCliqueProb_le_div`, `randomCliqueProb_eq_div`,
  `card_mSubsets_superset`, `measureReal_allCliquesSelected`, `le_choose_of_mul_pow_le`,
  `choose_sub_le_choose_mul_pow_div`, `copyCount_le_pow_of_verts_subset`,
  `integral_finset_sum_finite`, `chosenCliqueCount`, `hasLaw_chosenCliqueCount`.
- Clique count concentration: `randomCliqueGraph_cliqueCount_lower`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal NNReal Topology Asymptotics

/-! ### 1. Random Clique Graph Model and Binomial Laws -/

section RandomCliqueModel

/-- The activation probability `min 1 (max 0 (u / n.choose m))` for each `m`-subset in
`G_{u, m, n}`. -/
noncomputable def randomCliqueProb (u : ℝ) (m n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (u / (n.choose m : ℝ))), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Sample space of `m`-subset indicator vectors on `Fin n`. -/
abbrev CliqueSampleSpace (n m : ℕ) : Type := {C : Finset (Fin n) // C.card = m} → Bool

/-- Product Bernoulli probability measure on `CliqueSampleSpace n m` where each `m`-subset is
chosen independently with probability `randomCliqueProb u m n`. -/
noncomputable def randomCliqueMeasure (u : ℝ) (m n : ℕ) : Measure (CliqueSampleSpace n m) :=
  Measure.pi fun _ : {C : Finset (Fin n) // C.card = m} ↦ Ber(true, false, randomCliqueProb u m n)

/-- The random clique graph `G_{u, m, n}(ω)` on `Fin n`, whose edges join distinct vertices
contained together in at least one active `m`-subset `C` (`ω C = true`). -/
def randomCliqueGraph {n : ℕ} (m : ℕ) (ω : CliqueSampleSpace n m) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ C : {C : Finset (Fin n) // C.card = m}, ω C = true ∧ x ∈ C.1 ∧ y ∈ C.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨C, hC, hx, hy⟩ := h.2; ⟨C, hC, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `randomCliqueGraph`. -/
@[simp]
theorem randomCliqueGraph_adj {n m : ℕ} (ω : CliqueSampleSpace n m) (x y : Fin n) :
    (randomCliqueGraph m ω).Adj x y ↔
      x ≠ y ∧ ∃ C : {C : Finset (Fin n) // C.card = m}, ω C = true ∧ x ∈ C.1 ∧ y ∈ C.1 :=
  Iff.rfl

/-- Upper bound `randomCliqueProb u m n ≤ u / n.choose m` for `0 ≤ u`. -/
lemma randomCliqueProb_le_div {u : ℝ} (hu : 0 ≤ u) (m n : ℕ) :
    (randomCliqueProb u m n : ℝ) ≤ u / (n.choose m : ℝ) :=
  max_le (div_nonneg hu (Nat.cast_nonneg _)) (min_le_right 1 _)

/-- Exact value `randomCliqueProb u m n = u / n.choose m` when `0 ≤ u ≤ n.choose m`. -/
lemma randomCliqueProb_eq_div {u : ℝ} (hu0 : 0 ≤ u) {m n : ℕ}
    (hu1 : u ≤ (n.choose m : ℝ)) :
    (randomCliqueProb u m n : ℝ) = u / (n.choose m : ℝ) := by
  have hnonneg : 0 ≤ u / (n.choose m : ℝ) := div_nonneg hu0 (Nat.cast_nonneg _)
  have hle1 : u / (n.choose m : ℝ) ≤ 1 := by
    rcases (Nat.cast_nonneg (α := ℝ) (n.choose m)).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one hpos).mpr hu1
  change max 0 (min 1 (u / (n.choose m : ℝ))) = u / (n.choose m : ℝ)
  rw [min_eq_right hle1, max_eq_right hnonneg]

private lemma card_mSubsets (n m : ℕ) :
    Fintype.card {C : Finset (Fin n) // C.card = m} = n.choose m := by
  let e : {C : Finset (Fin n) // C.card = m} ≃ (Finset.univ : Finset (Fin n)).powersetCard m :=
    { toFun := fun C ↦ ⟨C.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, C.2⟩⟩
      invFun := fun C ↦ ⟨C.1, (Finset.mem_powersetCard.mp C.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Number of `m`-subsets of `Fin n` containing a fixed subset `A` of size `#A ≤ m`. -/
lemma card_mSubsets_superset {n m : ℕ} {A : Finset (Fin n)} (hAm : #A ≤ m) :
    #(Finset.univ.filter (fun C : {C : Finset (Fin n) // C.card = m} ↦ A ⊆ C.1)) =
      (n - #A).choose (m - #A) := by
  let S := Finset.univ.filter (fun C : {C : Finset (Fin n) // C.card = m} ↦ A ⊆ C.1)
  let T := (Finset.univ \ A).powersetCard (m - #A)
  let f : S → T := fun C ↦ ⟨C.1.1 \ A, Finset.mem_powersetCard.mpr
    ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Subset.refl A), by
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp C.2).2, C.1.2]⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun C₁ C₂ h ↦ ?_, fun D ↦ ?_⟩
    · apply Subtype.ext; apply Subtype.ext
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp C₁.2).2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp C₂.2).2,
        show C₁.1.1 \ A = C₂.1.1 \ A from congrArg Subtype.val h]
    · obtain ⟨hDsub, hDcard⟩ := Finset.mem_powersetCard.mp D.2
      have hdisj : Disjoint A D.1 :=
        Finset.disjoint_left.mpr fun x hxA hxD ↦ (Finset.mem_sdiff.mp (hDsub hxD)).2 hxA
      have hcard : (A ∪ D.1).card = m := by rw [Finset.card_union_of_disjoint hdisj, hDcard]; omega
      exact ⟨⟨⟨A ∪ D.1, hcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩⟩,
        Subtype.ext (Finset.union_sdiff_cancel_left hdisj)⟩
  rw [← Fintype.card_coe S, Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ, Fintype.card_fin]

private lemma hasLaw_sum_toNat_randomCliqueMeasure (u : ℝ) (m n : ℕ)
    (S : Finset {C : Finset (Fin n) // C.card = m}) :
    HasLaw (fun ω : CliqueSampleSpace n m ↦ ∑ C ∈ S, (ω C).toNat)
      Bin(#S, randomCliqueProb u m n) (randomCliqueMeasure u m n) := by
  let p := randomCliqueProb u m n
  let μ : {C : Finset (Fin n) // C.card = m} → Measure Bool := fun _ ↦ Ber(true, false, p)
  have hpi : iIndepFun (fun C (ω : CliqueSampleSpace n m) ↦ (ω C).toNat) (Measure.pi μ) := by
    simpa [Function.comp_def] using (iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ Bool.toNat) (fun _ ↦ Measurable.of_discrete)
  have hcoord (C : {C : Finset (Fin n) // C.card = m}) :
      HasLaw (fun ω : CliqueSampleSpace n m ↦ (ω C).toNat) Ber((1 : ℕ), 0, p) (Measure.pi μ) :=
    (⟨Measurable.of_discrete.aemeasurable, by simp [μ]⟩ :
      HasLaw Bool.toNat Ber((1 : ℕ), 0, p) (μ C)).comp (measurePreserving_eval μ C).hasLaw
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (hpi.precomp (Subtype.val_injective (p := (· ∈ S)))) (fun i ↦ hcoord i.1)
  have hrewrite : (fun ω : CliqueSampleSpace n m ↦ ∑ i : S, (ω i.1).toNat) =
      (fun ω : CliqueSampleSpace n m ↦ ∑ C ∈ S, (ω C).toNat) :=
    funext fun ω ↦ Finset.sum_coe_sort S (fun C ↦ (ω C).toNat)
  rwa [hrewrite, Fintype.card_coe] at hsum

/-- Probability that every `m`-subset in `S` is selected under `randomCliqueMeasure u m n`. -/
lemma measureReal_allCliquesSelected (u : ℝ) (m n : ℕ)
    (S : Finset {C : Finset (Fin n) // C.card = m}) :
    (randomCliqueMeasure u m n).real {ω | ∀ C ∈ S, ω C = true} =
      (randomCliqueProb u m n : ℝ) ^ #S := by
  have hset : {ω : CliqueSampleSpace n m | ∀ C ∈ S, ω C = true} =
      {ω : CliqueSampleSpace n m | ∑ C ∈ S, (ω C).toNat = #S} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hall ↦ (Finset.sum_congr rfl (g := fun _ ↦ 1) fun C hC ↦ by simp [hall C hC]).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_one]), fun hsum C hC ↦ ?_⟩
    by_contra hfalse; have hne := Bool.eq_false_iff.mpr hfalse
    have hlt : ∑ D ∈ S, (ω D).toNat < ∑ _D ∈ S, 1 :=
      Finset.sum_lt_sum (fun D _ ↦ by cases ω D <;> simp) ⟨C, hC, by simp [hne]⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hlt; omega
  rw [hset, (hasLaw_sum_toNat_randomCliqueMeasure u m n S).measureReal_eq
    (measurableSet_singleton #S)]
  change Bin(#S, randomCliqueProb u m n).real {#S} = (randomCliqueProb u m n : ℝ) ^ #S
  rw [binomial_real_singleton]; simp

private lemma descFactorial_eq_prod_range (n a : ℕ) :
    n.descFactorial a = ∏ i ∈ Finset.range a, (n - i) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.descFactorial_succ, ih, Finset.prod_range_succ, mul_comm]

private lemma descFactorial_mul_pow_le {a m n : ℕ} (ham : a ≤ m) (hmn : m ≤ n) :
    (m.descFactorial a : ℝ) * (n : ℝ) ^ a ≤ (n.descFactorial a : ℝ) * (m : ℝ) ^ a := by
  have hnat : m.descFactorial a * n ^ a ≤ n.descFactorial a * m ^ a := by
    rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range]
    calc (∏ i ∈ Finset.range a, (m - i)) * n ^ a
        = ∏ i ∈ Finset.range a, (m - i) * n := by simp [Finset.prod_mul_distrib]
      _ ≤ ∏ i ∈ Finset.range a, (n - i) * m := Finset.prod_le_prod fun i hi ↦ by
          rw [Finset.mem_range] at hi; zify [show i ≤ m by omega, show i ≤ n by omega]; nlinarith
      _ = (∏ i ∈ Finset.range a, (n - i)) * m ^ a := by simp [Finset.prod_mul_distrib]
  exact_mod_cast hnat

private lemma pow_le_choose_mul_pow {m n : ℕ} (hmn : m ≤ n) :
    (n : ℝ) ^ m ≤ (n.choose m : ℝ) * (m : ℝ) ^ m := by
  have h1 := descFactorial_mul_pow_le (le_refl m) hmn
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at h1; push_cast at h1
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  nlinarith

/-- If `a ≤ m ≤ n` and `u * m ^ a ≤ n ^ a`, then `u ≤ n.choose m`. -/
lemma le_choose_of_mul_pow_le {u : ℝ} {a m n : ℕ}
    (ham : a ≤ m) (hmn : m ≤ n) (hu : u * (m : ℝ) ^ a ≤ (n : ℝ) ^ a) : u ≤ (n.choose m : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; have ha0 : a = 0 := by omega
    subst ha0; simpa using hu
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmnR : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr (by exact_mod_cast hmn)
    have h1 : u ≤ ((n : ℝ) / (m : ℝ)) ^ a := by
      rw [div_pow, le_div_iff₀ (pow_pos hm_pos a)]; exact hu
    have h2 : ((n : ℝ) / (m : ℝ)) ^ a ≤ ((n : ℝ) / (m : ℝ)) ^ m := pow_le_pow_right₀ hmnR ham
    have h3 : ((n : ℝ) / (m : ℝ)) ^ m ≤ (n.choose m : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos hm_pos m)]; exact pow_le_choose_mul_pow hmn
    linarith

private lemma choose_mul_self_eq_pred : ∀ {k l : ℕ}, 1 ≤ l → l ≤ k →
    k.choose l * l = (k - 1).choose (l - 1) * k
  | 0, _, _, _ => by omega
  | _, 0, _, _ => by omega
  | k + 1, l + 1, _, _ => by
    simp only [Nat.add_sub_cancel]
    have h1 : (l + 1) * (l.factorial * (k + 1).choose (l + 1)) =
        (k + 1) * (l.factorial * k.choose l) := by
      have hL : (l + 1) * (l.factorial * (k + 1).choose (l + 1)) =
          (k + 1).descFactorial (l + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ, mul_assoc]
      have hR : (k + 1) * (l.factorial * k.choose l) = (k + 1).descFactorial (l + 1) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range,
          descFactorial_eq_prod_range, Finset.prod_range_succ']
        simp [Nat.mul_comm]
      exact hL.trans hR.symm
    have h2 : l.factorial * ((k + 1).choose (l + 1) * (l + 1)) =
        l.factorial * (k.choose l * (k + 1)) := by linarith
    exact Nat.mul_left_cancel (Nat.factorial_pos l) h2

private lemma choose_mul_descFactorial_eq : ∀ {a m n : ℕ}, a ≤ m → m ≤ n →
    n.choose m * m.descFactorial a = (n - a).choose (m - a) * n.descFactorial a
  | 0, _, _, _, _ => by simp
  | a + 1, m, n, ham, hmn => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have ih := choose_mul_descFactorial_eq (a := a) (m := m) (n := n) (by omega) hmn
    have hstep := choose_mul_self_eq_pred (k := n - a) (l := m - a) (by omega) (by omega)
    rw [Nat.sub_sub, Nat.sub_sub] at hstep
    calc n.choose m * ((m - a) * m.descFactorial a)
        = (n.choose m * m.descFactorial a) * (m - a) := by ring
      _ = ((n - a).choose (m - a) * (m - a)) * n.descFactorial a := by rw [ih]; ring
      _ = (n - (a + 1)).choose (m - (a + 1)) * ((n - a) * n.descFactorial a) := by
          rw [hstep]; ring

/-- Ratio inequality `(n - a).choose (m - a) ≤ n.choose m * (m / n) ^ a`. -/
lemma choose_sub_le_choose_mul_pow_div {a m n : ℕ}
    (ham : a ≤ m) (hmn : m ≤ n) (hn : 1 ≤ n) :
    ((n - a).choose (m - a) : ℝ) ≤ (n.choose m : ℝ) * ((m : ℝ) / (n : ℝ)) ^ a := by
  have hchooseR : (n.choose m : ℝ) * (m.descFactorial a : ℝ) =
      ((n - a).choose (m - a) : ℝ) * (n.descFactorial a : ℝ) := by
    exact_mod_cast choose_mul_descFactorial_eq ham hmn
  have hdf := descFactorial_mul_pow_le ham hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hndf_pos : (0 : ℝ) < (n.descFactorial a : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hn_pos a), ← mul_le_mul_iff_left₀ hndf_pos]
  calc ((n - a).choose (m - a) : ℝ) * (n : ℝ) ^ a * (n.descFactorial a : ℝ)
      = ((n - a).choose (m - a) : ℝ) * (n.descFactorial a : ℝ) * (n : ℝ) ^ a := by ring
    _ = (n.choose m : ℝ) * (m.descFactorial a : ℝ) * (n : ℝ) ^ a := by rw [← hchooseR]
    _ = (n.choose m : ℝ) * ((m.descFactorial a : ℝ) * (n : ℝ) ^ a) := by ring
    _ ≤ (n.choose m : ℝ) * ((n.descFactorial a : ℝ) * (m : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_left hdf (Nat.cast_nonneg _)
    _ = (n.choose m : ℝ) * (m : ℝ) ^ a * (n.descFactorial a : ℝ) := by ring

/-- Upper bound `G.copyCount F ≤ (#S) ^ v(F)` when every copy of `F` in `G` has vertex set inside
`S`. -/
lemma copyCount_le_pow_of_verts_subset {W V : Type*} [Fintype W] [Fintype V]
    (F : SimpleGraph W) (G : SimpleGraph V) (S : Finset V)
    (hS : ∀ H : G.Subgraph, Nonempty (F ≃g H.coe) → H.verts ⊆ (S : Set V)) :
    G.copyCount F ≤ (#S) ^ Fintype.card W := by
  classical
  have hsub_le : ∀ A B : G.Subgraph, ∀ (eA : Nonempty (F ≃g A.coe)) (eB : Nonempty (F ≃g B.coe)),
      (∀ w, (eA.some w).1 = (eB.some w).1) → A ≤ B := by
    intro A B eA eB hAB; refine ⟨fun a ha ↦ ?_, fun a b hadj ↦ ?_⟩
    · obtain ⟨w, hw⟩ := eA.some.surjective ⟨a, ha⟩
      have ha' : (eA.some w).1 = a := congrArg Subtype.val hw
      rw [← ha', hAB w]; exact (eB.some w).2
    · obtain ⟨w₁, hw₁⟩ := eA.some.surjective ⟨a, A.edge_vert hadj⟩
      obtain ⟨w₂, hw₂⟩ := eA.some.surjective ⟨b, A.edge_vert hadj.symm⟩
      have ha' : (eA.some w₁).1 = a := congrArg Subtype.val hw₁
      have hb' : (eA.some w₂).1 = b := congrArg Subtype.val hw₂
      have hadjA : A.coe.Adj (eA.some w₁) (eA.some w₂) :=
        (A.coe_adj _ _).mpr (by rw [ha', hb']; exact hadj)
      have hadj2 : B.Adj (eB.some w₁).1 (eB.some w₂).1 :=
        (B.coe_adj (eB.some w₁) (eB.some w₂)).mp
          ((eB.some.map_rel_iff.trans eA.some.map_rel_iff.symm).mpr hadjA)
      rwa [← hAB w₁, ← hAB w₂, ha', hb'] at hadj2
  by_cases hW : IsEmpty W
  · rw [Fintype.card_eq_zero, pow_zero, copyCount]
    let g : G.Subgraph → (W → V) := fun _ w ↦ hW.elim w
    refine (Finset.card_le_card_of_injOn g (t := Fintype.piFinset fun _ : W ↦ S)
      (fun _ _ ↦ Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun w ↦ hW.elim w))
      (fun H₁ h₁ H₂ h₂ _ ↦ ?_)).trans_eq (by simp)
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact le_antisymm (hsub_le H₁ H₂ h₁.2 h₂.2 fun w ↦ hW.elim w)
      (hsub_le H₂ H₁ h₂.2 h₁.2 fun w ↦ hW.elim w)
  · obtain ⟨w₀⟩ := not_isEmpty_iff.mp hW
    by_cases hS0 : S = ∅
    · subst hS0
      have hemp : (Finset.univ.filter fun G' : G.Subgraph ↦ Nonempty (F ≃g G'.coe)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro H _ hH
        exact Finset.notMem_empty _ (Finset.mem_coe.mp (hS H hH (hH.some w₀).2))
      rw [copyCount, hemp, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨v₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
      rw [copyCount]
      let g : G.Subgraph → (W → V) := fun H w ↦
        if h : Nonempty (F ≃g H.coe) then (h.some w).1 else v₀
      refine (Finset.card_le_card_of_injOn g (t := Fintype.piFinset fun _ : W ↦ S)
        (fun H hH ↦ ?_) (fun H₁ h₁ H₂ h₂ heq ↦ ?_)).trans_eq ?_
      · rw [Finset.mem_coe, Finset.mem_filter] at hH; rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro w; dsimp only [g]; rw [dite_eq_left hH.2]
        exact Finset.mem_coe.mp (hS H hH.2 (hH.2.some w).2)
      · rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        have hφ : ∀ w : W, (h₁.2.some w).1 = (h₂.2.some w).1 := fun w ↦ by
          have hw := congrFun heq w; dsimp only [g] at hw
          rwa [dite_eq_left h₁.2, dite_eq_left h₂.2] at hw
        exact le_antisymm (hsub_le H₁ H₂ h₁.2 h₂.2 hφ) (hsub_le H₂ H₁ h₂.2 h₁.2 fun w ↦ (hφ w).symm)
      · simp [Fintype.card_piFinset]

/-- Linearity of Bochner expectation over finite sums on finite measurable spaces. -/
lemma integral_finset_sum_finite {α ι : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → α → ℝ) : ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  have := Fintype.ofFinite α
  simp_rw [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

end RandomCliqueModel

local instance instIsProbabilityMeasureRandomClique (u : ℝ) (m n : ℕ) :
    IsProbabilityMeasure (randomCliqueMeasure u m n) := by
  unfold randomCliqueMeasure; infer_instance

/-! ### 2. Clique Count Concentration -/

section CliqueCountConcentration

/-- The number `Y(G_{u,m,n})` of active `m`-subsets chosen in `ω`. -/
def chosenCliqueCount {n : ℕ} (m : ℕ) (ω : CliqueSampleSpace n m) : ℕ :=
  ∑ C : {C : Finset (Fin n) // C.card = m}, (ω C).toNat

private def cliqueMult {n : ℕ} (m : ℕ) (ω : CliqueSampleSpace n m) (A : Finset (Fin n)) : ℕ :=
  ∑ C : {C : Finset (Fin n) // C.card = m}, if A ⊆ C.1 then (ω C).toNat else 0

private lemma sum_cliqueMult_eq {n m r : ℕ} (ω : CliqueSampleSpace n m) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, cliqueMult m ω A =
      m.choose r * chosenCliqueCount m ω := by
  unfold cliqueMult chosenCliqueCount; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hfilter : ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A ↦ A ⊆ C.1) =
      C.1.powersetCard r := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, C.2]

private lemma card_pos_cliqueMult_le_cliqueCount {n m r : ℕ} (ω : CliqueSampleSpace n m) :
    #(((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A ↦ 1 ≤ cliqueMult m ω A)) ≤
      cliqueCount (randomCliqueGraph m ω) r := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset]; refine Finset.card_le_card fun A hA ↦ ?_
  obtain ⟨hApow, hpos⟩ := Finset.mem_filter.mp hA
  rw [mem_cliqueFinset_iff, isNClique_iff]
  refine ⟨fun x hx y hy hxy ↦ ?_, (Finset.mem_powersetCard.mp hApow).2⟩
  obtain ⟨C, _, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : cliqueMult m ω A ≠ 0)
  by_cases hAC : A ⊆ C.1
  · simp only [hAC, ↓reduceIte] at hC; exact ⟨hxy, C, by cases h : ω C <;> simp_all, hAC hx, hAC hy⟩
  · simp only [hAC, ↓reduceIte, ne_eq, not_true_eq_false] at hC

/-- Binomial distribution law of `chosenCliqueCount m` under `randomCliqueMeasure u m n`. -/
lemma hasLaw_chosenCliqueCount (u : ℝ) (m n : ℕ) :
    HasLaw (chosenCliqueCount m) Bin(n.choose m, randomCliqueProb u m n)
      (randomCliqueMeasure u m n) := by
  have h := hasLaw_sum_toNat_randomCliqueMeasure u m n Finset.univ
  rw [Finset.card_univ, card_mSubsets] at h; exact h

private lemma hasLaw_cliqueMult (u : ℝ) (m n : ℕ) {A : Finset (Fin n)} {r : ℕ}
    (hA : A.card = r) (hrm : r ≤ m) :
    HasLaw (fun ω : CliqueSampleSpace n m ↦ cliqueMult m ω A)
      Bin((n - r).choose (m - r), randomCliqueProb u m n) (randomCliqueMeasure u m n) := by
  let S := Finset.univ.filter (fun C : {C : Finset (Fin n) // C.card = m} ↦ A ⊆ C.1)
  have hrew : (fun ω : CliqueSampleSpace n m ↦ cliqueMult m ω A) =
      (fun ω : CliqueSampleSpace n m ↦ ∑ C ∈ S, (ω C).toNat) :=
    funext fun ω ↦ (Finset.sum_filter _ _).symm
  rw [hrew, ← show #S = (n - r).choose (m - r) by rw [card_mSubsets_superset (by omega), hA]]
  exact hasLaw_sum_toNat_randomCliqueMeasure u m n S

private lemma measureReal_cliqueMult_ge_two_pow {r i : ℕ} (hr : 2 ≤ r) (hi : 4 ≤ i)
    {u : ℝ} {m n : ℕ} (hu : 1 ≤ u) (hmr : 2 * r ≤ m) (humr : u * (m : ℝ) ^ r ≤ (n : ℝ) ^ r)
    {A : Finset (Fin n)} (hA : A.card = r) :
    (randomCliqueMeasure u m n).real {ω | 2 ^ i ≤ cliqueMult m ω A} ≤
      ((randomCliqueProb u m n : ℝ) * ((n - r).choose (m - r) : ℝ)) * Real.exp (-(2 : ℝ) ^ i) := by
  have hmn : m ≤ n := by
    have h1 : (m : ℝ) ^ r ≤ (n : ℝ) ^ r := by nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ r by positivity]
    exact_mod_cast (Nat.pow_le_pow_iff_left (by omega : r ≠ 0)).mp (by exact_mod_cast h1)
  have hn_pos : 1 ≤ n := by omega
  have hp_eq : (randomCliqueProb u m n : ℝ) = u / (n.choose m : ℝ) :=
    randomCliqueProb_eq_div (by linarith) (le_choose_of_mul_pow_le (by omega) hmn humr)
  set μA : ℝ := (randomCliqueProb u m n : ℝ) * ((n - r).choose (m - r) : ℝ)
  have hμA_pos : 0 < μA := by
    rw [show μA = (randomCliqueProb u m n : ℝ) * ((n - r).choose (m - r) : ℝ) from rfl, hp_eq]
    exact mul_pos (div_pos (by linarith) (Nat.cast_pos.mpr (Nat.choose_pos hmn)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hμA_le_one : μA ≤ 1 := by
    have hchoose_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsub := choose_sub_le_choose_mul_pow_div (a := r) (by omega) hmn hn_pos
    calc μA = (u / (n.choose m : ℝ)) * ((n - r).choose (m - r) : ℝ) := by rw [← hp_eq]
      _ ≤ (u / (n.choose m : ℝ)) * ((n.choose m : ℝ) * ((m : ℝ) / (n : ℝ)) ^ r) := by gcongr
      _ = u * (m : ℝ) ^ r / (n : ℝ) ^ r := by
          rw [div_pow]; field_simp [hchoose_pos.ne', (pow_pos hn_posR r).ne']
      _ ≤ 1 := (div_le_one (pow_pos hn_posR r)).mpr humr
  set x : ℝ := (2 : ℝ) ^ i
  have hx16 : (16 : ℝ) ≤ x :=
    (show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hi
  set δ : ℝ := x / μA - 1
  have hδ_nn : 0 ≤ δ := by have : 1 ≤ x / μA := (one_le_div hμA_pos).mpr (by linarith); linarith
  have h1d : (1 + δ) * μA = x := by dsimp only [δ]; field_simp [hμA_pos.ne']; ring
  have hset_eq : {ω : CliqueSampleSpace n m | 2 ^ i ≤ cliqueMult m ω A} =
      {ω : CliqueSampleSpace n m | (1 + δ) * μA ≤ (cliqueMult m ω A : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, h1d, x]; exact_mod_cast Iff.rfl
  rw [hset_eq]
  refine (measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial
    (hasLaw_cliqueMult u m n hA (by omega)) hδ_nn).trans ?_
  have hbennett : -μA * bennettRate δ ≤ Real.log μA - x := by
    rw [bennettRate_def, show 1 + δ = x / μA by dsimp only [δ]; ring,
      Real.log_div (by positivity) hμA_pos.ne']
    have halg : -μA * (x / μA * (Real.log x - Real.log μA) - (x / μA - 1)) =
        Real.log μA + (x - 1) * Real.log μA + x * (1 - Real.log x) - μA := by
      field_simp [hμA_pos.ne']; ring
    rw [halg]
    have hlogμ : Real.log μA ≤ 0 := Real.log_nonpos hμA_pos.le hμA_le_one
    have hexp2 : Real.exp 2 < x := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 < 9 :=
        (show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num) ▸
          (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)).trans_eq (by norm_num)
      linarith
    have hlogx : 2 < Real.log x := (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp2
    have h1 : (x - 1) * Real.log μA ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hlogμ
    have h2 : x * (1 - Real.log x) ≤ -x := by nlinarith
    linarith
  calc Real.exp (-μA * bennettRate δ) ≤ Real.exp (Real.log μA - x) := Real.exp_le_exp.mpr hbennett
    _ = μA * Real.exp (-x) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hμA_pos]

private noncomputable def heavyContrib (L k : ℕ) : ℝ :=
  if 2 ^ (L + 1) ≤ k then (2 : ℝ) * (k : ℝ) else 0

private lemma integral_heavyContrib_le {r L : ℕ} (hr : 2 ≤ r) (hL : 3 ≤ L)
    {u : ℝ} {m n : ℕ} (hu : 1 ≤ u) (hmr : 2 * r ≤ m) (humr : u * (m : ℝ) ^ r ≤ (n : ℝ) ^ r)
    {A : Finset (Fin n)} (hA : A.card = r) :
    ∫ ω, heavyContrib L (cliqueMult m ω A) ∂(randomCliqueMeasure u m n) ≤
      ((randomCliqueProb u m n : ℝ) * ((n - r).choose (m - r) : ℝ)) *
        (20 * (4 / 5 : ℝ) ^ (L + 1)) := by
  let M : ℕ := n.choose m + L + 2
  let term (j : ℕ) (ω : CliqueSampleSpace n m) : ℝ :=
    (2 : ℝ) ^ (j + 2) *
      ({ω' : CliqueSampleSpace n m | 2 ^ j ≤ cliqueMult m ω' A}.indicator (fun _ ↦ (1 : ℝ)) ω)
  have hterm_nn (j : ℕ) (ω : CliqueSampleSpace n m) : 0 ≤ term j ω :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hpt : ∀ ω : CliqueSampleSpace n m,
      heavyContrib L (cliqueMult m ω A) ≤ ∑ j ∈ Finset.Ico (L + 1) M, term j ω := by
    intro ω; unfold heavyContrib; split_ifs with hge
    · have hk_lt : cliqueMult m ω A < 2 ^ M := by
        have hle : cliqueMult m ω A ≤ ∑ _C : {C : Finset (Fin n) // C.card = m}, 1 :=
          Finset.sum_le_sum fun C _ ↦ by split_ifs <;> cases ω C <;> simp
        simp only [Finset.sum_const, Finset.card_univ, card_mSubsets, smul_eq_mul, mul_one] at hle
        exact lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := M))
      let S := (Finset.Ico (L + 1) M).filter (fun j ↦ 2 ^ j ≤ cliqueMult m ω A)
      have hSne : S.Nonempty :=
        ⟨L + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hge⟩⟩
      let i := S.max' hSne
      obtain ⟨hi_ico, hi_lo⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      have hi_hi : cliqueMult m ω A < 2 ^ (i + 1) := by
        by_contra hnot
        have hi1_lt_M : i + 1 < M := by
          by_contra hgeM
          have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : M ≤ i + 1); omega
        have := Finset.le_max' S (i + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi_ico).1; omega, hi1_lt_M⟩, by omega⟩)
        omega
      have hle_i : (2 : ℝ) * (cliqueMult m ω A : ℝ) ≤ term i ω := by
        dsimp only [term]; rw [Set.indicator_of_mem hi_lo, mul_one]
        have hltR : (cliqueMult m ω A : ℝ) < (2 : ℝ) ^ (i + 1) := by exact_mod_cast hi_hi
        have hpow : (2 : ℝ) ^ (i + 2) = 2 * (2 : ℝ) ^ (i + 1) := by ring
        linarith
      exact hle_i.trans (Finset.single_le_sum (fun j _ ↦ hterm_nn j ω) hi_ico)
    · exact Finset.sum_nonneg fun j _ ↦ hterm_nn j ω
  set μA : ℝ := (randomCliqueProb u m n : ℝ) * ((n - r).choose (m - r) : ℝ)
  have hμA_nn : 0 ≤ μA := mul_nonneg (unitInterval.nonneg _) (Nat.cast_nonneg _)
  have hint_mono : ∫ ω, heavyContrib L (cliqueMult m ω A) ∂(randomCliqueMeasure u m n) ≤
      ∑ j ∈ Finset.Ico (L + 1) M,
        (2 : ℝ) ^ (j + 2) * (randomCliqueMeasure u m n).real {ω | 2 ^ j ≤ cliqueMult m ω A} := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
    rw [integral_finset_sum_finite]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term]
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete,
      smul_eq_mul, mul_one]
  have he_le : 2 * (Real.exp 1)⁻¹ ≤ (4 / 5 : ℝ) := by
    have hsum3 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
      pow_two, div_one, zero_add] at hsum3
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1 : ∑ j ∈ Finset.Ico (L + 1) M,
      (2 : ℝ) ^ (j + 2) * (randomCliqueMeasure u m n).real {ω | 2 ^ j ≤ cliqueMult m ω A} ≤
      ∑ j ∈ Finset.Ico (L + 1) M, μA * (4 * (4 / 5 : ℝ) ^ j) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj4 : 4 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
    have htail := measureReal_cliqueMult_ge_two_pow hr hj4 hu hmr humr hA
    have hj_le_pow : (j : ℝ) ≤ (2 : ℝ) ^ j := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := j))
    have hexp_le : Real.exp (-(2 : ℝ) ^ j) ≤ ((Real.exp 1)⁻¹) ^ j := by
      calc Real.exp (-(2 : ℝ) ^ j) ≤ Real.exp (-(j : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 1) ^ (-(j : ℝ)) := by rw [← Real.exp_mul, one_mul]
        _ = ((Real.exp 1)⁻¹) ^ j := by
            rw [Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_natCast, inv_pow]
    calc (2 : ℝ) ^ (j + 2) * (randomCliqueMeasure u m n).real {ω | 2 ^ j ≤ cliqueMult m ω A}
        ≤ (2 : ℝ) ^ (j + 2) * (μA * Real.exp (-(2 : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (2 : ℝ) ^ (j + 2) * (μA * ((Real.exp 1)⁻¹) ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hμA_nn) (by positivity)
      _ = μA * (4 * (2 * (Real.exp 1)⁻¹) ^ j) := by
          rw [mul_pow, show (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j by ring]; ring
      _ ≤ μA * (4 * (4 / 5 : ℝ) ^ j) := by gcongr
  have hgeom : ∑ j ∈ Finset.Ico (L + 1) M, (4 / 5 : ℝ) ^ j ≤ 5 * (4 / 5 : ℝ) ^ (L + 1) := by
    have hshift : ∑ j ∈ Finset.Ico (L + 1) M, (4 / 5 : ℝ) ^ j =
        (4 / 5 : ℝ) ^ (L + 1) * ∑ k ∈ Finset.range (M - (L + 1)), (4 / 5 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun j _ ↦ j - (L + 1))
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨k + (L + 1), Finset.mem_Ico.mpr ⟨by omega, by
          rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
        (fun j hj ↦ by
          rw [Finset.mem_Ico] at hj; rw [← pow_add, show L + 1 + (j - (L + 1)) = j by omega])
    rw [hshift]
    have hrange : ∑ k ∈ Finset.range (M - (L + 1)), (4 / 5 : ℝ) ^ k ≤ 5 := by
      rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (4 / 5 : ℝ) ^ (M - (L + 1)) := by positivity
      linarith [show ((4 / 5 : ℝ) ^ (M - (L + 1)) - 1) / (4 / 5 - 1) =
        5 * (1 - (4 / 5 : ℝ) ^ (M - (L + 1))) by ring]
    nlinarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (L + 1) by positivity]
  calc ∫ ω, heavyContrib L (cliqueMult m ω A) ∂(randomCliqueMeasure u m n)
      ≤ μA * (4 * ∑ j ∈ Finset.Ico (L + 1) M, (4 / 5 : ℝ) ^ j) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum] at h1; exact hint_mono.trans h1
    _ ≤ μA * (4 * (5 * (4 / 5 : ℝ) ^ (L + 1))) := by gcongr
    _ = μA * (20 * (4 / 5 : ℝ) ^ (L + 1)) := by ring

/-- **Clique count lower tail in `G_{u, m, n}`**: for every `r ≥ 2`, there
exists `δ > 0` such that whenever `1 ≤ u`, `2 * r ≤ m`, and `u * m ^ r ≤ n ^ r`, the random clique
graph `G_{u, m, n}` has more than `δ * u * m ^ r` cliques of size `r` with probability `> δ`. -/
theorem randomCliqueGraph_cliqueCount_lower {r : ℕ} (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {u : ℝ} {m n : ℕ},
        1 ≤ u → 2 * r ≤ m → u * (m : ℝ) ^ r ≤ (n : ℝ) ^ r →
        δ < (randomCliqueMeasure u m n).real
          {ω | δ * u * (m : ℝ) ^ r < (cliqueCount (randomCliqueGraph m ω) r : ℝ)} := by
  let L : ℕ := 35
  let δ : ℝ := min (1 / 18 : ℝ) (1 / ((2 : ℝ) ^ (L + r + 3) * (r.factorial : ℝ)))
  refine ⟨δ, lt_min (by norm_num) (by positivity), ?_⟩
  intro u m n hu hmr humr
  have hmn : m ≤ n := by
    have h1 : (m : ℝ) ^ r ≤ (n : ℝ) ^ r := by nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ r by positivity]
    exact_mod_cast (Nat.pow_le_pow_iff_left (by omega : r ≠ 0)).mp (by exact_mod_cast h1)
  have hp_eq : (randomCliqueProb u m n : ℝ) = u / (n.choose m : ℝ) :=
    randomCliqueProb_eq_div (by linarith) (le_choose_of_mul_pow_le (by omega) hmn humr)
  have hchoose_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hmeanY : (randomCliqueProb u m n : ℝ) * (n.choose m : ℝ) = u := by
    rw [hp_eq, div_mul_cancel₀ _ hchoose_pos.ne']
  have hY_low :
      (randomCliqueMeasure u m n).real {ω | (chosenCliqueCount m ω : ℝ) ≤ u / 2} < 8 / 9 := by
    have h1 := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
      (hasLaw_chosenCliqueCount u m n) (δ := 1 / 2) (by norm_num)
    rw [hmeanY] at h1
    have hrew : {ω : CliqueSampleSpace n m | (chosenCliqueCount m ω : ℝ) ≤ (1 - 1 / 2) * u} =
        {ω : CliqueSampleSpace n m | (chosenCliqueCount m ω : ℝ) ≤ u / 2} := by
      ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hrew] at h1
    have hexp1 : Real.exp (-u * (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-1 / 8) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-1 / 8 : ℝ) < 8 / 9 := by
      have hlt : (9 / 8 : ℝ) < Real.exp (1 / 8) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 8 : ℝ) ≠ 0)]
      rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by norm_num, Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    linarith
  let heavyTot (ω : CliqueSampleSpace n m) : ℝ :=
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, heavyContrib L (cliqueMult m ω A)
  have hheavy_int :
      ∫ ω, heavyTot ω ∂(randomCliqueMeasure u m n) ≤ (1 / 72 : ℝ) * (u * (m.choose r : ℝ)) := by
    rw [integral_finset_sum_finite]
    have hterm :
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∫ ω, heavyContrib L (cliqueMult m ω A) ∂(randomCliqueMeasure u m n) ≤
        (n.choose r : ℝ) * (((randomCliqueProb u m n : ℝ) * ((n - r).choose (m - r) : ℝ)) *
          (20 * (4 / 5 : ℝ) ^ (L + 1))) :=
      (Finset.sum_le_sum fun A hA ↦ integral_heavyContrib_le hr (by omega : 3 ≤ L) hu hmr humr
        (Finset.mem_powersetCard.mp hA).2).trans_eq (by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul])
    have hcomb : (n.choose r : ℝ) *
        ((randomCliqueProb u m n : ℝ) * ((n - r).choose (m - r) : ℝ)) =
          u * (m.choose r : ℝ) := by
      have hnatR : (n.choose r : ℝ) * ((n - r).choose (m - r) : ℝ) =
          (n.choose m : ℝ) * (m.choose r : ℝ) := by
        have hnat : n.choose r * (n - r).choose (m - r) = n.choose m * m.choose r := by
          have h := choose_mul_descFactorial_eq (a := r) (m := m) (n := n) (by omega) hmn
          have h1 : n.choose r * r.factorial * (n - r).choose (m - r) =
              n.choose m * (m.choose r * r.factorial) := by
            rw [mul_comm (n.choose r), mul_comm (m.choose r),
              ← Nat.descFactorial_eq_factorial_mul_choose,
              ← Nat.descFactorial_eq_factorial_mul_choose]; linarith
          exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r) (by linarith)
        exact_mod_cast hnat
      rw [hp_eq]
      calc (n.choose r : ℝ) * (u / (n.choose m : ℝ) * ((n - r).choose (m - r) : ℝ))
          = u / (n.choose m : ℝ) * ((n.choose r : ℝ) * ((n - r).choose (m - r) : ℝ)) := by ring
        _ = u * (m.choose r : ℝ) := by rw [hnatR]; field_simp [hchoose_pos.ne']
    have hL_const : (20 : ℝ) * (4 / 5 : ℝ) ^ (L + 1) ≤ 1 / 72 := by norm_num [L]
    nlinarith [show (0 : ℝ) ≤ u * (m.choose r : ℝ) by positivity]
  have hheavy_nn : 0 ≤ᵐ[randomCliqueMeasure u m n] heavyTot := Filter.Eventually.of_forall fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ by unfold heavyContrib; split_ifs <;> positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hheavy_nn Integrable.of_finite
    ((1 / 4 : ℝ) * (u * (m.choose r : ℝ)))
  have hum_pos : 0 < u * (m.choose r : ℝ) :=
    mul_pos (by linarith) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hheavy_tail :
      (randomCliqueMeasure u m n).real
        {ω | (1 / 4 : ℝ) * (u * (m.choose r : ℝ)) ≤ heavyTot ω} ≤ 1 / 18 :=
    le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 1 / 4 * (u * (m.choose r : ℝ)))
  let E₁ : Set (CliqueSampleSpace n m) := {ω | (chosenCliqueCount m ω : ℝ) ≤ u / 2}
  let E₂ : Set (CliqueSampleSpace n m) :=
    {ω | (1 / 4 : ℝ) * (u * (m.choose r : ℝ)) ≤ heavyTot ω}
  have hunion_lt : (randomCliqueMeasure u m n).real (E₁ ∪ E₂) < 17 / 18 :=
    lt_of_le_of_lt (measureReal_union_le E₁ E₂) (by linarith)
  have hcompl_gt : 1 / 18 < (randomCliqueMeasure u m n).real (E₁ ∪ E₂)ᶜ := by
    rw [measureReal_compl MeasurableSet.of_discrete]; simp only [probReal_univ]; linarith
  have hsubset : (E₁ ∪ E₂)ᶜ ⊆
      {ω | δ * u * (m : ℝ) ^ r < (cliqueCount (randomCliqueGraph m ω) r : ℝ)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, E₁, E₂, Set.mem_ofPred_eq, not_le] at hω
    obtain ⟨hY_gt, hH_lt⟩ := hω
    have hdouble : (m.choose r : ℝ) * (chosenCliqueCount m ω : ℝ) ≤
        (2 : ℝ) ^ (L + 1) * (cliqueCount (randomCliqueGraph m ω) r : ℝ) + heavyTot ω := by
      have hsum_nat : ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (cliqueMult m ω A : ℝ) = (m.choose r : ℝ) * (chosenCliqueCount m ω : ℝ) := by
        exact_mod_cast sum_cliqueMult_eq ω
      have hcard_nat :
          (#(((Finset.univ : Finset (Fin n)).powersetCard r).filter
            (fun A ↦ 1 ≤ cliqueMult m ω A)) : ℝ) ≤
            (cliqueCount (randomCliqueGraph m ω) r : ℝ) := by
        exact_mod_cast card_pos_cliqueMult_le_cliqueCount ω
      rw [← hsum_nat]
      have hpt_le : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (cliqueMult m ω A : ℝ) ≤
            (if 1 ≤ cliqueMult m ω A then (2 : ℝ) ^ (L + 1) else 0) +
              heavyContrib L (cliqueMult m ω A) := by
        intro A _; unfold heavyContrib; by_cases h1 : 1 ≤ cliqueMult m ω A
        · by_cases hL : 2 ^ (L + 1) ≤ cliqueMult m ω A
          · simp only [h1, ↓reduceIte, hL]
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (L + 1) by positivity]
          · simp only [h1, ↓reduceIte, hL, add_zero]; push Not at hL; exact_mod_cast hL.le
        · have h0 : cliqueMult m ω A = 0 := by omega
          simp [h0]
      calc ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (cliqueMult m ω A : ℝ)
          ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              ((if 1 ≤ cliqueMult m ω A then (2 : ℝ) ^ (L + 1) else 0) +
                heavyContrib L (cliqueMult m ω A)) := Finset.sum_le_sum hpt_le
        _ = (2 : ℝ) ^ (L + 1) *
              (#(((Finset.univ : Finset (Fin n)).powersetCard r).filter
                (fun A ↦ 1 ≤ cliqueMult m ω A)) : ℝ) + heavyTot ω := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
        _ ≤ (2 : ℝ) ^ (L + 1) * (cliqueCount (randomCliqueGraph m ω) r : ℝ) + heavyTot ω := by
            gcongr
    have hchoose_r_pos : (0 : ℝ) < (m.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hclq_lower1 : (1 / 4 : ℝ) * (u * (m.choose r : ℝ)) <
        (2 : ℝ) ^ (L + 1) * (cliqueCount (randomCliqueGraph m ω) r : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (u * (m.choose r : ℝ)) <
          (m.choose r : ℝ) * (chosenCliqueCount m ω : ℝ) := by
        linarith [mul_lt_mul_of_pos_left hY_gt hchoose_r_pos,
          show (m.choose r : ℝ) * (u / 2) = (1 / 2 : ℝ) * (u * (m.choose r : ℝ)) by ring]
      have hsum_lt : (1 / 4 : ℝ) * (u * (m.choose r : ℝ)) + (1 / 4 : ℝ) * (u * (m.choose r : ℝ)) <
          (2 : ℝ) ^ (L + 1) * (cliqueCount (randomCliqueGraph m ω) r : ℝ) +
            (1 / 4 : ℝ) * (u * (m.choose r : ℝ)) := by
        rw [show (1 / 4 : ℝ) * (u * (m.choose r : ℝ)) + (1 / 4 : ℝ) * (u * (m.choose r : ℝ)) =
          (1 / 2 : ℝ) * (u * (m.choose r : ℝ)) by ring]
        exact h1.trans_le (hdouble.trans (add_le_add_right hH_lt.le _))
      exact lt_of_add_lt_add_right hsum_lt
    have hchoose_mr : (m : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤ (m.choose r : ℝ) := by
      have hnat : m ^ r ≤ 2 ^ r * (m.choose r * r.factorial) := by
        rw [mul_comm (m.choose r), ← Nat.descFactorial_eq_factorial_mul_choose,
          descFactorial_eq_prod_range]
        calc m ^ r = ∏ _i ∈ Finset.range r, m := by simp
          _ ≤ ∏ i ∈ Finset.range r, 2 * (m - i) := Finset.prod_le_prod fun i hi ↦ by
              rw [Finset.mem_range] at hi; omega
          _ = 2 ^ r * ∏ i ∈ Finset.range r, (m - i) := by simp [Finset.prod_mul_distrib]
      have hnatR : (m : ℝ) ^ r ≤ (2 : ℝ) ^ r * ((m.choose r : ℝ) * (r.factorial : ℝ)) := by
        exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]; linarith
    have hu_pos : (0 : ℝ) < u := by linarith
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ r * (r.factorial : ℝ) := by positivity
    have h3 : (1 / 4 : ℝ) * (u * ((m : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)))) <
        (2 : ℝ) ^ (L + 1) * (cliqueCount (randomCliqueGraph m ω) r : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hchoose_mr hu_pos.le) (by norm_num)) hclq_lower1
    have h4 := mul_lt_mul_of_pos_right h3
      (show (0 : ℝ) < 4 * ((2 : ℝ) ^ r * (r.factorial : ℝ)) by positivity)
    have hleft : (1 / 4 : ℝ) * (u * ((m : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)))) *
        (4 * ((2 : ℝ) ^ r * (r.factorial : ℝ))) = u * (m : ℝ) ^ r := by field_simp [hden_pos.ne']
    have hright : (2 : ℝ) ^ (L + 1) * (cliqueCount (randomCliqueGraph m ω) r : ℝ) *
        (4 * ((2 : ℝ) ^ r * (r.factorial : ℝ))) =
        (cliqueCount (randomCliqueGraph m ω) r : ℝ) *
          ((2 : ℝ) ^ (L + r + 3) * (r.factorial : ℝ)) := by rw [pow_add, pow_add]; norm_num; ring
    rw [hleft, hright] at h4
    have hclq_lower2 : u * (m : ℝ) ^ r / ((2 : ℝ) ^ (L + r + 3) * (r.factorial : ℝ)) <
        (cliqueCount (randomCliqueGraph m ω) r : ℝ) := (div_lt_iff₀ (by positivity)).mpr h4
    have hδ_mul : δ * u * (m : ℝ) ^ r ≤
        u * (m : ℝ) ^ r / ((2 : ℝ) ^ (L + r + 3) * (r.factorial : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 18 : ℝ)
        (1 / ((2 : ℝ) ^ (L + r + 3) * (r.factorial : ℝ)))) (by positivity : 0 ≤ u * (m : ℝ) ^ r)
      linarith [show δ * u * (m : ℝ) ^ r = δ * (u * (m : ℝ) ^ r) by ring,
        one_div_mul_eq_div ((2 : ℝ) ^ (L + r + 3) * (r.factorial : ℝ)) (u * (m : ℝ) ^ r)]
    simp only [Set.mem_ofPred_eq]; linarith
  exact lt_of_le_of_lt (min_le_left _ _)
    (lt_of_lt_of_le hcompl_gt (measureReal_mono hsubset (measure_ne_top _ _)))

end CliqueCountConcentration

end Papers.arxiv_2312_08265
