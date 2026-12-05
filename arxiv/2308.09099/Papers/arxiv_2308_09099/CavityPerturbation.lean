module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099 (v1),
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09099.CavityCorollaries

import Mathlib.Probability.Independence.Basic

/-!
# Surviving-Spin Cavity Identity, Disorder Restriction, and Fixed-Point Perturbation

This module establishes the structural and analytic bridge from the $(M + 1)$-spin multi-species
Sherrington--Kirkpatrick (MSK) system to its $M$-spin cavity subsystem in Section 2.2 of Wu
(`arXiv:2308.09099v1`), under standard Lean axioms:

1. The surviving-spin single-site cavity identity expressing $\langle \sigma_j \rangle$ ($j \ne i$)
   as a ratio of cavity Gibbs expectations at $\beta_- = \beta \sqrt{M / (M + 1)}$.
2. Restriction of an $(M + 1)$-spin MSK disorder law `IsMskDisorder` to an $M$-spin cavity disorder
   law together with an independent species-$s$ Gaussian probe vector `IsMskProbe`.
3. $O(1 / N)$ empirical species-weight and fixed-point perturbation bounds comparing
   `mskFixedPoint Δ2 lam β h` and `mskFixedPoint Δ2 lam' β' h` uniformly in the external field $h$.

## Main declarations

- `Papers.arxiv_2308_09099.measurable_mskExpect_of_measurable`,
  `Papers.arxiv_2308_09099.abs_mskExpect_le_of_bdd`: general measurability and boundedness of
  finite-volume MSK Gibbs expectations.
- `Papers.arxiv_2308_09099.cavity_surviving_spin_identity`: exact cavity identity for surviving
  spins $\langle \sigma_{i.\mathrm{succAbove}(k)} \rangle$.
- `Papers.arxiv_2308_09099.sum_speciesSet_erase_eq_erase`,
  `Papers.arxiv_2308_09099.sum_speciesSet_erase_eq_succAbove`: reindexing punctured species sums.
- `Papers.arxiv_2308_09099.cavity_isMskDisorder_and_probe`: cavity disorder and probe inheritance.
- `Papers.arxiv_2308_09099.lamN_cavity_sub_le`: $|\lambda_{t, M}^{(-i)} - \lambda_{t, M + 1}| \le
  1 / (M + 1)$.
- `Papers.arxiv_2308_09099.abs_fpStep_sub_lam_le`,
  `Papers.arxiv_2308_09099.sum_abs_mskFixedPoint_cavity_sub_le`,
  `Papers.arxiv_2308_09099.abs_onsager_coeff_cavity_sub_le`: uniform $O(1 / N)$ fixed-point and
  Onsager reaction-coefficient perturbation bounds.

## Source correspondence

In `main.tex` (`arXiv:2308.09099v1`, Section 2.2):
- Cavity decomposition (`main.tex:420-439`, `main.tex:470-478`): `cavity_surviving_spin_identity`,
  `cavity_isMskDisorder_and_probe`.
- `\label{lem:close-q}` (`main.tex:441-468`, applied on `main.tex:479-482`):
  `sum_abs_mskFixedPoint_cavity_sub_le`, `abs_onsager_coeff_cavity_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology Matrix.Norms.L2Operator

/-! ### 1. Surviving-Spin Cavity Identity and Cavity Disorder Inheritance -/

section CavitySurvivingSpinAndDisorder

/-- General measurability of finite-volume MSK Gibbs expectations under entrywise measurable
disorder. -/
theorem measurable_mskExpect_of_measurable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Fin N → Fin N → ℝ} (hg : ∀ a b : Fin N, Measurable (fun ω ↦ g ω a b))
    (β h : ℝ) (f : (Fin N → Bool) → ℝ) :
    Measurable (fun ω : Ω ↦ mskExpect β h N (g ω) f) := by
  have hm_field : Measurable (fun ω : Ω ↦ mskField β N (g ω)) := by
    refine Measurable.of_eval fun σ ↦ ?_
    simp only [mskField_def]
    exact measurable_const.mul (Finset.measurable_sum _ fun a _ ↦
      Finset.measurable_sum _ fun b _ ↦ ((hg a b).mul measurable_const).mul measurable_const)
  have hm_rw : ∀ σ : Fin N → Bool,
      Measurable (fun ω : Ω ↦ replicaWeight h (mskField β N (g ω)) σ) := fun σ ↦ by
    have hc : Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x σ) := by
      simp only [replicaWeight_def, replicaPartition_def]
      fun_prop (disch := intro _; exact
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    exact hc.measurable.comp hm_field
  have heq : (fun ω : Ω ↦ mskExpect β h N (g ω) f) =
      fun ω ↦ ∑ σ : Fin N → Bool, replicaWeight h (mskField β N (g ω)) σ * f σ :=
    funext fun ω ↦ mskExpect_eq_sum_replicaWeight β h (g ω) f
  rw [heq]
  exact Finset.measurable_sum _ fun σ _ ↦ (hm_rw σ).mul measurable_const

/-- Pointwise bound $|\langle f \rangle| \le B$ whenever $|f(\sigma)| \le B$ for all $\sigma$. -/
theorem abs_mskExpect_le_of_bdd {N : ℕ} (β h : ℝ) (g : Fin N → Fin N → ℝ)
    {f : (Fin N → Bool) → ℝ} {B : ℝ} (hf : ∀ σ, |f σ| ≤ B) :
    |mskExpect β h N g f| ≤ B := by
  rw [mskExpect_eq_sum_replicaWeight]
  obtain ⟨hw_nn, _, hw_sum⟩ := replicaWeight_bounds h (mskField β N g)
  calc |∑ σ : Fin N → Bool, replicaWeight h (mskField β N g) σ * f σ|
      ≤ ∑ σ : Fin N → Bool, |replicaWeight h (mskField β N g) σ * f σ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Fin N → Bool, replicaWeight h (mskField β N g) σ * B := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw_nn σ)]
        exact mul_le_mul_of_nonneg_left (hf σ) (hw_nn σ)
    _ = B := by rw [← Finset.sum_mul, hw_sum, one_mul]

private lemma isingBoltzmannWeight_insertNth_eq (β h : ℝ) (M : ℕ)
    (g : Fin (M + 1) → Fin (M + 1) → ℝ) (i : Fin (M + 1)) (ε : Bool) (τ : Fin M → Bool) :
    isingBoltzmannWeight 1 (mskCoupling β (M + 1) g) (fun _ ↦ h)
        (@Fin.insertNth _ (fun _ ↦ Bool) i ε τ) =
      isingBoltzmannWeight 1 (mskCoupling (βMinus β M) M (cavityCouplingG g i)) (fun _ ↦ h) τ *
        cavityFieldWeight β h M g i ε τ := by
  have hcoupl : ∀ k l : Fin M,
      mskCoupling β (M + 1) g (i.succAbove k) (i.succAbove l) =
        mskCoupling (βMinus β M) M (cavityCouplingG g i) k l := fun k l ↦ by
    rcases eq_or_ne M 0 with rfl | hM
    · exact Fin.elim0 k
    · simp only [mskCoupling_apply, Fin.succAbove_lt_succAbove_iff, cavityCouplingG_def,
        βMinus_div_sqrt β (Nat.pos_of_ne_zero hM)]
  simp only [isingBoltzmannWeight_def, neg_one_mul, cavityFieldWeight_def, ← Real.exp_add]
  congr 1
  simp only [isingHamiltonian_def]
  have houter : (∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
      mskCoupling β (M + 1) g a b *
        isingSpin ((@Fin.insertNth _ (fun _ ↦ Bool) i ε τ) a) *
        isingSpin ((@Fin.insertNth _ (fun _ ↦ Bool) i ε τ) b)) =
      (∑ k : Fin M, ∑ l : Fin M,
        mskCoupling (βMinus β M) M (cavityCouplingG g i) k l *
          isingSpin (τ k) * isingSpin (τ l)) +
      2 * (isingSpin ε * ((β / Real.sqrt ((M + 1 : ℕ) : ℝ)) *
        ∑ k : Fin M,
          (if i < i.succAbove k then g i (i.succAbove k) else g (i.succAbove k) i) *
            isingSpin (τ k))) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp_rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, mskCoupling_diag, zero_mul, zero_add]
    have hsymm : ∀ k : Fin M,
        mskCoupling β (M + 1) g (i.succAbove k) i * isingSpin (τ k) * isingSpin ε =
        mskCoupling β (M + 1) g i (i.succAbove k) * isingSpin ε * isingSpin (τ k) := fun k ↦ by
      have hs := congrFun (congrFun (mskCoupling_isSymm β (M + 1) g) i) (i.succAbove k)
      simp only [Matrix.transpose_apply] at hs; rw [hs]; ring
    simp_rw [hsymm, Finset.sum_add_distrib, hcoupl]
    have hcross : (∑ k : Fin M, mskCoupling β (M + 1) g i (i.succAbove k) *
        isingSpin ε * isingSpin (τ k)) =
        isingSpin ε * ((β / Real.sqrt ((M + 1 : ℕ) : ℝ)) *
          ∑ k : Fin M,
            (if i < i.succAbove k then g i (i.succAbove k) else g (i.succAbove k) i) *
              isingSpin (τ k)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mskCoupling_apply]
      split_ifs with h1 h2
      · ring
      · ring
      · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) (Fin.succAbove_ne i k)
    rw [hcross]; ring
  have hfield : (∑ a : Fin (M + 1),
      h * isingSpin ((@Fin.insertNth _ (fun _ ↦ Bool) i ε τ) a)) =
      (∑ k : Fin M, h * isingSpin (τ k)) + h * isingSpin ε := by
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
    simp_rw [Fin.insertNth_apply_succAbove]; ring
  rw [houter, hfield]; ring

/-- Surviving-spin cavity identity: for any system size $M + 1$, disorder $g$, site $i$, and
surviving cavity coordinate $k \in \mathrm{Fin}\, M$,
$$\langle \sigma_{i.\mathrm{succAbove}(k)} \rangle =
\frac{\langle \tau_k \, \mathrm{Av}\, \tilde{\mathcal{E}}_s \rangle_{s-}}
{\langle \mathrm{Av}\, \tilde{\mathcal{E}}_s \rangle_{s-}}.$$ -/
theorem cavity_surviving_spin_identity (β h : ℝ) (M : ℕ)
    (g : Fin (M + 1) → Fin (M + 1) → ℝ) (i : Fin (M + 1)) (k : Fin M) :
    mskExpect β h (M + 1) g (fun σ ↦ isingSpin (σ (i.succAbove k))) =
      mskExpect (βMinus β M) h M (cavityCouplingG g i)
        (fun τ ↦ isingSpin (τ k) * spinAvg (fun ε ↦ cavityFieldWeight β h M g i ε τ)) /
      mskExpect (βMinus β M) h M (cavityCouplingG g i)
        (fun τ ↦ spinAvg fun ε ↦ cavityFieldWeight β h M g i ε τ) := by
  let e : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) :=
    Fin.insertNthEquiv (fun _ : Fin (M + 1) ↦ Bool) i
  have hsum_split : ∀ F : (Fin (M + 1) → Bool) → ℝ,
      (∑ σ : Fin (M + 1) → Bool, F σ) =
        ∑ τ : Fin M → Bool,
          (F (@Fin.insertNth _ (fun _ ↦ Bool) i true τ) +
            F (@Fin.insertNth _ (fun _ ↦ Bool) i false τ)) := fun F ↦ by
    rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [e, Fin.insertNthEquiv]
  have hfin_M1 : @Finset.univ (Fin (M + 1) → Bool) (Fintype.ofFinite _) = Finset.univ := by
    congr 1; exact Subsingleton.elim _ _
  have hfin_M : @Finset.univ (Fin M → Bool) (Fintype.ofFinite _) = Finset.univ := by
    congr 1; exact Subsingleton.elim _ _
  have hZ : mskPartition β h (M + 1) g =
      2 * (mskPartition (βMinus β M) h M (cavityCouplingG g i) *
        mskExpect (βMinus β M) h M (cavityCouplingG g i)
          (fun τ ↦ spinAvg fun ε ↦ cavityFieldWeight β h M g i ε τ)) := by
    rw [mskPartition_def, isingPartition_def, hfin_M1, hsum_split]
    simp_rw [isingBoltzmannWeight_insertNth_eq, ← mul_add]
    rw [mskExpect_def, isingExpect_eq_sum, ← mskPartition_def, hfin_M,
      mul_div_cancel₀ _ (mskPartition_pos _ _ _ _).ne', Finset.mul_sum]
    congr 1; ext τ; simp only [spinAvg_def]; ring
  have hnum : (∑ ω : Fin (M + 1) → Bool,
      isingBoltzmannWeight 1 (mskCoupling β (M + 1) g) (fun _ ↦ h) ω *
        isingSpin (ω (i.succAbove k))) =
      2 * (mskPartition (βMinus β M) h M (cavityCouplingG g i) *
        mskExpect (βMinus β M) h M (cavityCouplingG g i)
          (fun τ ↦ isingSpin (τ k) * spinAvg (fun ε ↦ cavityFieldWeight β h M g i ε τ))) := by
    rw [hsum_split]
    simp_rw [Fin.insertNth_apply_succAbove, isingBoltzmannWeight_insertNth_eq]
    rw [mskExpect_def, isingExpect_eq_sum, ← mskPartition_def, hfin_M,
      mul_div_cancel₀ _ (mskPartition_pos _ _ _ _).ne', Finset.mul_sum]
    congr 1; ext τ; simp only [spinAvg_def]; ring
  rw [mskExpect_def, isingExpect_eq_sum, ← mskPartition_def, hfin_M1, hnum, hZ]
  have hZcav_ne : mskPartition (βMinus β M) h M (cavityCouplingG g i) ≠ 0 :=
    (mskPartition_pos _ _ _ _).ne'
  have hden_ne : mskExpect (βMinus β M) h M (cavityCouplingG g i)
      (fun τ ↦ spinAvg fun ε ↦ cavityFieldWeight β h M g i ε τ) ≠ 0 := by
    intro h0; have hp := mskPartition_pos β h (M + 1) g; rw [hZ, h0, mul_zero, mul_zero] at hp
    exact lt_irrefl 0 hp
  field_simp [hZcav_ne, hden_ne]

/-- Partitioning a punctured sum $\sum_{j \ne i} F(j)$ across species blocks $I_t \setminus \{i\}$.
-/
theorem sum_speciesSet_erase_eq_erase {m N : ℕ} (species : Fin N → Fin m)
    (i : Fin N) (F : Fin N → ℝ) :
    (∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i, F j) =
      ∑ j ∈ Finset.univ.erase i, F j := by
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun t ↦ (speciesSet species t).erase i) :=
    fun t₁ _ t₂ _ hne ↦ (speciesSet_disjoint species hne).mono
      (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  rw [← Finset.sum_biUnion hdisj]
  have hbi : (Finset.univ.biUnion fun t : Fin m ↦ (speciesSet species t).erase i) =
      Finset.univ.erase i := by
    ext j
    simp [Finset.mem_erase, mem_speciesSet_iff]
  rw [hbi]

/-- Reindexing a species-partitioned punctured sum on `Fin (M + 1)` over `Fin M` via
`i.succAbove`. -/
theorem sum_speciesSet_erase_eq_succAbove {m M : ℕ} (species : Fin (M + 1) → Fin m)
    (i : Fin (M + 1)) (F : Fin (M + 1) → ℝ) :
    (∑ t : Fin m, ∑ j ∈ (speciesSet species t).erase i, F j) =
      ∑ k : Fin M, F (i.succAbove k) := by
  rw [sum_speciesSet_erase_eq_erase]
  have h1 := Finset.add_sum_erase Finset.univ F (Finset.mem_univ i)
  have h2 := Fin.sum_univ_succAbove F i
  linarith

/-- Deleting site $i$ of species $s$ from an $(M + 1)$-spin MSK disorder `IsMskDisorder` yields a
valid $M$-spin cavity disorder `IsMskDisorder` together with an independent species-$s$ probe
vector `IsMskProbe`. -/
theorem cavity_isMskDisorder_and_probe {m M : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2_symm : Δ2.IsSymm)
    {species : Fin (M + 1) → Fin m} {s : Fin m} {i : Fin (M + 1)} (his : species i = s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin (M + 1) → Fin (M + 1) → ℝ} (hg : IsMskDisorder Δ2 species P g) :
    IsMskDisorder Δ2 (species ∘ i.succAbove) P (fun ω ↦ cavityCouplingG (g ω) i) ∧
      IsMskProbe Δ2 (species ∘ i.succAbove) s P (fun ω ↦ cavityCouplingG (g ω) i)
        (fun ω k ↦ if i < i.succAbove k then g ω i (i.succAbove k) else g ω (i.succAbove k) i) := by
  obtain ⟨hP, hmeas_g, hind, hlaw⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  let Idx1 := {p : Fin (M + 1) × Fin (M + 1) // p.1 < p.2}
  let Idx0 := {q : Fin M × Fin M // q.1 < q.2}
  let X : Idx1 → Ω → ℝ := fun p ω ↦ g ω p.1.1 p.1.2
  have hX_meas : ∀ p : Idx1, Measurable (X p) := fun p ↦ hmeas_g p.1.1 p.1.2
  let emb_cav : Idx0 → Idx1 := fun q ↦
    ⟨(i.succAbove q.1.1, i.succAbove q.1.2), Fin.succAbove_lt_succAbove_iff.mpr q.2⟩
  have hemb_cav_inj : Function.Injective emb_cav := by
    intro q₁ q₂ hq
    have hpair : (emb_cav q₁).1 = (emb_cav q₂).1 := congrArg Subtype.val hq
    have h1 : q₁.1.1 = q₂.1.1 := Fin.succAbove_right_injective (congrArg Prod.fst hpair)
    have h2 : q₁.1.2 = q₂.1.2 := Fin.succAbove_right_injective (congrArg Prod.snd hpair)
    exact Subtype.ext (Prod.ext h1 h2)
  have hdis_cav : IsMskDisorder Δ2 (species ∘ i.succAbove) P
      (fun ω ↦ cavityCouplingG (g ω) i) := by
    rw [isMskDisorder_def]
    refine ⟨hP, fun k l ↦ hmeas_g (i.succAbove k) (i.succAbove l),
      hind.precomp hemb_cav_inj, fun k l hkl ↦ ?_⟩
    simpa only [cavityCouplingG_def, Function.comp_apply] using
      hlaw (i.succAbove k) (i.succAbove l) (Fin.succAbove_lt_succAbove_iff.mpr hkl)
  let emb_probe : Fin M → Idx1 := fun k ↦
    if hik : i < i.succAbove k then ⟨(i, i.succAbove k), hik⟩
    else ⟨(i.succAbove k, i), show i.succAbove k < i from
      lt_of_le_of_ne (not_lt.mp hik) (Fin.succAbove_ne i k)⟩
  have hemb_probe_inj : Function.Injective emb_probe := by
    intro k₁ k₂ hk
    have hpair : (emb_probe k₁).1 = (emb_probe k₂).1 := congrArg Subtype.val hk
    dsimp only [emb_probe] at hpair
    split_ifs at hpair with h1 h2 h2
    · exact Fin.succAbove_right_injective (congrArg Prod.snd hpair)
    · exfalso; exact Fin.succAbove_ne i k₂ (congrArg Prod.fst hpair).symm
    · exfalso; exact Fin.succAbove_ne i k₁ (congrArg Prod.fst hpair)
    · exact Fin.succAbove_right_injective (congrArg Prod.fst hpair)
  let η : Ω → Fin M → ℝ := fun ω k ↦
    if i < i.succAbove k then g ω i (i.succAbove k) else g ω (i.succAbove k) i
  have hη_eq : ∀ k : Fin M, (fun ω ↦ η ω k) = X (emb_probe k) := fun k ↦ by
    ext ω; dsimp only [η, X, emb_probe]; split_ifs <;> rfl
  have hη_meas : ∀ k : Fin M, Measurable (fun ω ↦ η ω k) := fun k ↦ by
    rw [hη_eq k]; exact hX_meas (emb_probe k)
  have hη_ind : iIndepFun (fun k ω ↦ η ω k) P := by
    have heq : (fun k ω ↦ η ω k) = fun k ↦ X (emb_probe k) := funext hη_eq
    rw [heq]; exact hind.precomp hemb_probe_inj
  have hη_law : ∀ k : Fin M,
      HasLaw (fun ω ↦ η ω k)
        (gaussianReal 0 (Real.toNNReal (Δ2 s ((species ∘ i.succAbove) k)))) P := fun k ↦ by
    dsimp only [η, Function.comp_apply]
    split_ifs with hik
    · have hl := hlaw i (i.succAbove k) hik
      rwa [his] at hl
    · have hki : i.succAbove k < i :=
        lt_of_le_of_ne (not_lt.mp hik) (Fin.succAbove_ne i k)
      have hl := hlaw (i.succAbove k) i hki
      rw [hΔ2_symm.apply (species (i.succAbove k)) s]
      rwa [his] at hl
  let S_cav : Finset Idx1 := Finset.univ.image emb_cav
  let S_probe : Finset Idx1 := Finset.univ.image emb_probe
  have hdisj : Disjoint S_cav S_probe := by
    rw [Finset.disjoint_left]
    intro p hp_cav hp_pr
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp_cav
    obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hp_pr
    have hval : (emb_probe k).1 = (emb_cav q).1 := congrArg Subtype.val hk_eq
    dsimp only [emb_probe, emb_cav] at hval
    split_ifs at hval with hik
    · exact Fin.succAbove_ne i q.1.1 (congrArg Prod.fst hval).symm
    · exact Fin.succAbove_ne i q.1.2 (congrArg Prod.snd hval).symm
  have hind_sets := hind.indepFun_finset S_cav S_probe hdisj hX_meas
  let φ : (S_cav → ℝ) → (Idx0 → ℝ) := fun y q ↦
    y ⟨emb_cav q, Finset.mem_image_of_mem emb_cav (Finset.mem_univ q)⟩
  let ψ : (S_probe → ℝ) → (Fin M → ℝ) := fun y k ↦
    y ⟨emb_probe k, Finset.mem_image_of_mem emb_probe (Finset.mem_univ k)⟩
  have hφ_m : Measurable φ := Measurable.of_eval fun q ↦
    measurable_pi_apply (⟨emb_cav q, Finset.mem_image_of_mem emb_cav (Finset.mem_univ q)⟩ : S_cav)
  have hψ_m : Measurable ψ := Measurable.of_eval fun k ↦
    measurable_pi_apply
      (⟨emb_probe k, Finset.mem_image_of_mem emb_probe (Finset.mem_univ k)⟩ : S_probe)
  have hind_comp := hind_sets.comp hφ_m hψ_m
  have hcomp_l : (φ ∘ fun ω (p : S_cav) ↦ X p ω) =
      fun ω ↦ upperDisorder (cavityCouplingG (g ω) i) := by
    ext ω q
    simp only [Function.comp_apply, upperDisorder_apply, cavityCouplingG_def, φ, X, emb_cav]
  have hcomp_r : (ψ ∘ fun ω (p : S_probe) ↦ X p ω) = η := by
    ext ω k; exact (congrFun (hη_eq k) ω).symm
  rw [hcomp_l, hcomp_r] at hind_comp
  exact ⟨hdis_cav, (isMskProbe_def Δ2 (species ∘ i.succAbove) s P
    (fun ω ↦ cavityCouplingG (g ω) i) η).mpr ⟨hη_meas, hη_ind, hη_law, hind_comp⟩⟩

end CavitySurvivingSpinAndDisorder

/-! ### 2. Empirical Species-Weight and Fixed-Point Perturbation -/

section EmpiricalWeightAndFixedPointPerturbation

/-- Removing one spin from an $(M + 1)$-spin system ($M \ge 1$) perturbs each empirical species
weight `lamN` by at most $1 / (M + 1)$. -/
theorem lamN_cavity_sub_le {m M : ℕ} (hM : 0 < M) (species : Fin (M + 1) → Fin m)
    (i : Fin (M + 1)) (t : Fin m) :
    |lamN M (species ∘ i.succAbove) t - lamN (M + 1) species t| ≤
      1 / ((M + 1 : ℕ) : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  let c0 : ℝ := ((speciesSet (species ∘ i.succAbove) t).card : ℝ)
  let c1 : ℝ := ((speciesSet species t).card : ℝ)
  let δ : ℝ := if species i = t then 1 else 0
  have hc0_nn : 0 ≤ c0 := Nat.cast_nonneg _
  have hc0_le : c0 ≤ (M : ℝ) := by
    dsimp only [c0]
    exact_mod_cast (Finset.card_le_univ (speciesSet (species ∘ i.succAbove) t)).trans_eq
      (Fintype.card_fin M)
  have hδ_bdd : 0 ≤ δ ∧ δ ≤ 1 := by
    dsimp only [δ]; split_ifs <;> constructor <;> norm_num
  have hc1_eq : c1 = δ + c0 := by
    have hs1 : c1 = ∑ j : Fin (M + 1), (if species j = t then (1 : ℝ) else 0) := by
      dsimp only [c1]; rw [speciesSet_def, Finset.card_filter]; push_cast; rfl
    have hs0 : c0 = ∑ k : Fin M, (if species (i.succAbove k) = t then (1 : ℝ) else 0) := by
      dsimp only [c0]; rw [speciesSet_def, Finset.card_filter]; push_cast; rfl
    rw [hs1, Fin.sum_univ_succAbove _ i, ← hs0]
  have hdiff : lamN M (species ∘ i.succAbove) t - lamN (M + 1) species t =
      (c0 - δ * (M : ℝ)) / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
    rw [lamN_def, lamN_def]
    change c0 / (M : ℝ) - c1 / ((M + 1 : ℕ) : ℝ) = _
    have hM1_cast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    rw [hc1_eq, div_sub_div _ _ hM_pos.ne' hM1_pos.ne', hM1_cast]
    congr 1; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hM_pos hM1_pos)]
  have habs_num : |c0 - δ * (M : ℝ)| ≤ (M : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [hδ_bdd.1, hδ_bdd.2]
  calc |c0 - δ * (M : ℝ)| / ((M : ℝ) * ((M + 1 : ℕ) : ℝ))
      ≤ (M : ℝ) / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right habs_num (mul_pos hM_pos hM1_pos).le
    _ = 1 / ((M + 1 : ℕ) : ℝ) := by field_simp [hM_pos.ne']

/-- Coordinatewise Lipschitz bound of `fpStep` with respect to the species-weight vector `lam`. -/
theorem abs_fpStep_sub_lam_le {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) {lam₁ lam₂ : Fin m → ℝ}
    (hlam₁ : ∀ r, 0 ≤ lam₁ r) (hlam₂ : ∀ r, 0 ≤ lam₂ r)
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ)
    {q : Fin m → ℝ} (hq : q ∈ Set.Icc (0 : Fin m → ℝ) 1) (t : Fin m) :
    |fpStep Δ2 lam₁ β h q t - fpStep Δ2 lam₂ β h q t| ≤
      (2 * lamNorm (fun _ : Fin 1 ↦ (1 : ℝ)) 1) * β ^ 2 *
        ∑ r : Fin m, Δ2 t r * |lam₁ r - lam₂ r| := by
  let lam_u : Fin 1 → ℝ := fun _ ↦ 1
  let Δ2_u : Matrix (Fin 1) (Fin 1) ℝ := 1
  let q_u : Fin 1 → ℝ := 1
  have hmv_u : (Δ2_u * Matrix.diagonal lam_u).mulVec q_u = 1 := by
    ext i; fin_cases i; simp [Δ2_u, lam_u, q_u, Matrix.mulVec, dotProduct]
  have hmv_nn : ∀ (l : Fin m → ℝ), (∀ r, 0 ≤ l r) →
      0 ≤ (Δ2 * Matrix.diagonal l).mulVec q t := fun l hl ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (hΔ2 t r) (hl r)) (hq.1 r)
  have hfp_u : ∀ l : Fin m → ℝ,
      fpStep Δ2 l β h q t =
        fpStep Δ2_u lam_u (β * Real.sqrt ((Δ2 * Matrix.diagonal l).mulVec q t)) h q_u 0 :=
    fun l ↦ by
      rw [fpStep_def, fpStep_def, hmv_u, Pi.one_apply, Real.sqrt_one]
      congr 1; ext η; congr 2; ring
  set v₁ : ℝ := (Δ2 * Matrix.diagonal lam₁).mulVec q t
  set v₂ : ℝ := (Δ2 * Matrix.diagonal lam₂).mulVec q t
  have hv₁ : 0 ≤ v₁ := hmv_nn lam₁ hlam₁
  have hv₂ : 0 ≤ v₂ := hmv_nn lam₂ hlam₂
  set b₁ : ℝ := β * Real.sqrt v₁
  set b₂ : ℝ := β * Real.sqrt v₂
  have hb₁_nn : 0 ≤ b₁ := mul_nonneg hβ (Real.sqrt_nonneg _)
  have hb₂_nn : 0 ≤ b₂ := mul_nonneg hβ (Real.sqrt_nonneg _)
  rw [hfp_u lam₁, hfp_u lam₂]
  have hcs := sum_abs_le_sqrt_sum_inv_mul_lamNorm (lam := lam_u) (fun _ ↦ zero_lt_one)
    (cavityFpStep Δ2_u lam_u b₁ h q_u - cavityFpStep Δ2_u lam_u b₂ h q_u)
  have hcs_lhs : ∑ s : Fin 1,
      |(cavityFpStep Δ2_u lam_u b₁ h q_u - cavityFpStep Δ2_u lam_u b₂ h q_u) s| =
      |fpStep Δ2_u lam_u b₁ h q_u 0 - fpStep Δ2_u lam_u b₂ h q_u 0| := by
    rw [Fin.sum_univ_one, Pi.sub_apply, cavityFpStep_eq_fpStep, cavityFpStep_eq_fpStep]
  have hsqrt1 : Real.sqrt (∑ s : Fin 1, (lam_u s)⁻¹) = 1 := by simp [lam_u]
  rw [hcs_lhs, hsqrt1, one_mul] at hcs
  have hΔ2_u_nn : ∀ a b : Fin 1, 0 ≤ Δ2_u a b := fun a b ↦ by
    fin_cases a; fin_cases b; simp [Δ2_u]
  have hbeta := lamNorm_cavityFpStep_sub_beta_le hΔ2_u_nn (fun _ ↦ zero_le_one)
    (βMax := b₁ + b₂) ⟨hb₁_nn, by linarith⟩ ⟨hb₂_nn, by linarith⟩ h
    (q := q_u) ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  rw [hmv_u] at hbeta
  have hprod_diff : (b₁ + b₂) * |b₁ - b₂| = β ^ 2 * |v₁ - v₂| := by
    have hsq1 : b₁ ^ 2 = β ^ 2 * v₁ := by dsimp only [b₁]; rw [mul_pow, Real.sq_sqrt hv₁]
    have hsq2 : b₂ ^ 2 = β ^ 2 * v₂ := by dsimp only [b₂]; rw [mul_pow, Real.sq_sqrt hv₂]
    rcases le_total b₂ b₁ with hle | hle
    · have hv_le : β ^ 2 * v₂ ≤ β ^ 2 * v₁ := by
        rw [← hsq1, ← hsq2]; exact pow_le_pow_left₀ hb₂_nn hle 2
      have hsub_nn : 0 ≤ β ^ 2 * (v₁ - v₂) := by linarith
      calc (b₁ + b₂) * |b₁ - b₂|
          = b₁ ^ 2 - b₂ ^ 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
        _ = |β ^ 2 * (v₁ - v₂)| := by rw [hsq1, hsq2, abs_of_nonneg hsub_nn]; ring
        _ = β ^ 2 * |v₁ - v₂| := by rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    · have hv_le : β ^ 2 * v₁ ≤ β ^ 2 * v₂ := by
        rw [← hsq1, ← hsq2]; exact pow_le_pow_left₀ hb₁_nn hle 2
      have hsub_np : β ^ 2 * (v₁ - v₂) ≤ 0 := by linarith
      calc (b₁ + b₂) * |b₁ - b₂|
          = b₂ ^ 2 - b₁ ^ 2 := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        _ = |β ^ 2 * (v₁ - v₂)| := by rw [hsq1, hsq2, abs_of_nonpos hsub_np]; ring
        _ = β ^ 2 * |v₁ - v₂| := by rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
  have h1 : |fpStep Δ2_u lam_u b₁ h q_u 0 - fpStep Δ2_u lam_u b₂ h q_u 0| ≤
      (2 * lamNorm lam_u 1) * β ^ 2 * |v₁ - v₂| := by
    calc |fpStep Δ2_u lam_u b₁ h q_u 0 - fpStep Δ2_u lam_u b₂ h q_u 0|
        ≤ 2 * (b₁ + b₂) * lamNorm lam_u 1 * |b₁ - b₂| := hcs.trans hbeta
      _ = (2 * lamNorm lam_u 1) * ((b₁ + b₂) * |b₁ - b₂|) := by ring
      _ = (2 * lamNorm lam_u 1) * β ^ 2 * |v₁ - v₂| := by rw [hprod_diff]; ring
  refine h1.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg (by norm_num) (lamNorm_nonneg _ _)) (sq_nonneg β)))
  have hmv_diff : v₁ - v₂ = ∑ r : Fin m, Δ2 t r * (lam₁ r - lam₂ r) * q r := by
    dsimp only [v₁, v₂]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hmv_diff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hqr0 : 0 ≤ q r := hq.1 r
  have hqr1 : q r ≤ 1 := hq.2 r
  rw [abs_mul, abs_mul, abs_of_nonneg (hΔ2 t r), abs_of_nonneg hqr0]
  exact (mul_le_mul_of_nonneg_left hqr1
    (mul_nonneg (hΔ2 t r) (abs_nonneg _))).trans_eq (mul_one _)

/-- Uniform $O(1 / N)$ fixed-point closeness between `mskFixedPoint Δ2 lam β h` and any
cavity-shifted fixed point `mskFixedPoint Δ2 lam' β' h` with $|lam_r - lam'_r| \le K / N$ and
$0 \le \beta - \beta' \le \beta / N$. -/
theorem sum_abs_mskFixedPoint_cavity_sub_le {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C_q : ℝ, 0 ≤ C_q ∧ ∀ {N : ℕ}, 0 < N →
      ∀ {lam' : Fin m → ℝ}, (∀ r, 0 < lam' r) → (∀ r, |lam r - lam' r| ≤ K / (N : ℝ)) →
      ∀ {β' : ℝ}, 0 ≤ β' → β' ≤ β → β - β' ≤ β / (N : ℝ) →
      β' < β₀ Δ2 lam' → ∀ (h : ℝ),
      ∑ t : Fin m, |mskFixedPoint Δ2 lam β h t - mskFixedPoint Δ2 lam' β' h t| ≤
        C_q / (N : ℝ) := by
  have hlam_pos : ∀ t, 0 < lam t := fun t ↦ ((isSpeciesWeights_iff.mp hlam).2.1 t).1
  have hlam_nn : ∀ t, 0 ≤ lam t := fun t ↦ (hlam_pos t).le
  have hβ0_pos : 0 < β₀ Δ2 lam := lt_of_le_of_lt hβ0 hβ
  have hβc_pos : 0 < βc Δ2 lam := by linarith [β₀_le_half_βc Δ2 lam]
  have hα : 1 ≤ indefiniteIndicator Δ2 := one_le_indefiniteIndicator Δ2
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lam)
  have heig := abs_eigenvalues_symmProfile_le_inv_sq_βc hΔ2_symm lam
  set L : ℝ := (β / βc Δ2 lam) ^ 2
  have hL_lt : L < 1 / 4 := (lamNorm_cavityFpStep_sub_le_highTemp hΔ2 hlam_pos hM hβc_pos hα hβ0
    hβ heig 0 (q₁ := 0) (q₂ := 0) ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
    ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩).1
  have h1mL : 0 < 1 - L := by linarith
  let Dtot : ℝ := ∑ t : Fin m, ∑ r : Fin m, Δ2 t r
  have hDtot_nn : 0 ≤ Dtot := Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun r _ ↦ hΔ2 t r
  let K_u : ℝ := 2 * lamNorm (fun _ : Fin 1 ↦ (1 : ℝ)) 1
  have hKu_nn : 0 ≤ K_u := mul_nonneg (by norm_num) (lamNorm_nonneg _ _)
  let C_num : ℝ := 2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) +
    (K_u * β ^ 2 * Dtot * K) * lamNorm lam 1
  let C_q : ℝ := Real.sqrt (∑ t : Fin m, (lam t)⁻¹) * (C_num / (1 - L))
  have hCq_nn : 0 ≤ C_q := by
    dsimp only [C_q, C_num]
    exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (add_nonneg
      (mul_nonneg (by positivity) (lamNorm_nonneg _ _))
      (mul_nonneg (by positivity) (lamNorm_nonneg _ _))) h1mL.le)
  refine ⟨C_q, hCq_nn,
    fun {N} hN {lam'} hlam'_pos hlam'_diff {β'} hβ'0 hβ'le hβ_diff hβ'_lt h ↦ ?_⟩
  obtain ⟨hq_mem, hq_fp⟩ := mskFixedPoint_spec hΔ2 hΔ2_symm hlam_pos hβ0 hβ h
  obtain ⟨hq'_mem, hq'_fp⟩ := mskFixedPoint_spec hΔ2 hΔ2_symm hlam'_pos hβ'0 hβ'_lt h
  set q := mskFixedPoint Δ2 lam β h
  set q' := mskFixedPoint Δ2 lam' β' h
  have hcont : lamNorm lam (fpStep Δ2 lam β h q - fpStep Δ2 lam β h q') ≤
      L * lamNorm lam (q - q') := by
    rw [← cavityFpStep_eq_fpStep, ← cavityFpStep_eq_fpStep]
    exact (lamNorm_cavityFpStep_sub_le_highTemp hΔ2 hlam_pos hM hβc_pos hα hβ0 hβ heig h
      hq_mem hq'_mem).2
  have hbeta_lip : lamNorm lam (fpStep Δ2 lam β h q' - fpStep Δ2 lam β' h q') ≤
      (2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1)) / (N : ℝ) := by
    rw [← cavityFpStep_eq_fpStep, ← cavityFpStep_eq_fpStep]
    have hb := lamNorm_cavityFpStep_sub_beta_le hΔ2 hlam_nn ⟨hβ0, le_rfl⟩ ⟨hβ'0, hβ'le⟩ h hq'_mem
    rw [abs_of_nonneg (sub_nonneg.mpr hβ'le)] at hb
    calc lamNorm lam (cavityFpStep Δ2 lam β h q' - cavityFpStep Δ2 lam β' h q')
        ≤ 2 * β * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1) * (β / (N : ℝ)) :=
          hb.trans (mul_le_mul_of_nonneg_left hβ_diff
            (mul_nonneg (by positivity) (lamNorm_nonneg _ _)))
      _ = (2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1)) / (N : ℝ) := by ring
  have hlam_lip : lamNorm lam (fpStep Δ2 lam β' h q' - fpStep Δ2 lam' β' h q') ≤
      ((K_u * β ^ 2 * Dtot * K) * lamNorm lam 1) / (N : ℝ) := by
    rw [mul_div_right_comm]
    refine lamNorm_le_of_coord_le hlam_nn (by positivity) fun t ↦ ?_
    simp only [Pi.sub_apply, Pi.one_apply, abs_one, mul_one]
    have hc := abs_fpStep_sub_lam_le hΔ2 hlam_nn (fun r ↦ (hlam'_pos r).le) hβ'0 h hq'_mem t
    have hβ'sq : β' ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ'0 hβ'le 2
    have hsum_t : ∑ r : Fin m, Δ2 t r * |lam r - lam' r| ≤ Dtot * (K / (N : ℝ)) := by
      have ht_le : ∑ r : Fin m, Δ2 t r ≤ Dtot :=
        Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun r _ ↦ hΔ2 a r) (Finset.mem_univ t)
      calc ∑ r : Fin m, Δ2 t r * |lam r - lam' r|
          ≤ ∑ r : Fin m, Δ2 t r * (K / (N : ℝ)) :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hlam'_diff r) (hΔ2 t r)
        _ = (∑ r : Fin m, Δ2 t r) * (K / (N : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ Dtot * (K / (N : ℝ)) := mul_le_mul_of_nonneg_right ht_le (by positivity)
    calc |fpStep Δ2 lam β' h q' t - fpStep Δ2 lam' β' h q' t|
        ≤ K_u * β' ^ 2 * (Dtot * (K / (N : ℝ))) :=
          hc.trans (mul_le_mul_of_nonneg_left hsum_t (mul_nonneg hKu_nn (sq_nonneg β')))
      _ ≤ K_u * β ^ 2 * (Dtot * (K / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ'sq hKu_nn) (by positivity)
      _ = (K_u * β ^ 2 * Dtot * K) / (N : ℝ) := by ring
  have hsplit : q - q' =
      (fpStep Δ2 lam β h q - fpStep Δ2 lam β h q') +
        ((fpStep Δ2 lam β h q' - fpStep Δ2 lam β' h q') +
          (fpStep Δ2 lam β' h q' - fpStep Δ2 lam' β' h q')) := by
    rw [hq_fp, hq'_fp]; ext t; simp
  have htri : lamNorm lam (q - q') ≤ L * lamNorm lam (q - q') + C_num / (N : ℝ) := by
    calc lamNorm lam (q - q')
        ≤ lamNorm lam (fpStep Δ2 lam β h q - fpStep Δ2 lam β h q') +
            (lamNorm lam (fpStep Δ2 lam β h q' - fpStep Δ2 lam β' h q') +
              lamNorm lam (fpStep Δ2 lam β' h q' - fpStep Δ2 lam' β' h q')) :=
          (hsplit ▸ lamNorm_triangle hlam_nn _ _).trans
            (add_le_add le_rfl (lamNorm_triangle hlam_nn _ _))
      _ ≤ L * lamNorm lam (q - q') +
            ((2 * β ^ 2 * lamNorm lam ((Δ2 * Matrix.diagonal lam).mulVec 1)) / (N : ℝ) +
              ((K_u * β ^ 2 * Dtot * K) * lamNorm lam 1) / (N : ℝ)) :=
          add_le_add hcont (add_le_add hbeta_lip hlam_lip)
      _ = L * lamNorm lam (q - q') + C_num / (N : ℝ) := by dsimp only [C_num]; ring
  have hnorm_le : lamNorm lam (q - q') ≤ (C_num / (1 - L)) / (N : ℝ) := by
    rw [div_div, le_div_iff₀ (mul_pos h1mL (Nat.cast_pos.mpr hN))]
    have h1 : (1 - L) * lamNorm lam (q - q') ≤ C_num / (N : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    calc lamNorm lam (q - q') * ((1 - L) * (N : ℝ))
        = ((1 - L) * lamNorm lam (q - q')) * (N : ℝ) := by ring
      _ ≤ (C_num / (N : ℝ)) * (N : ℝ) := h2
      _ = C_num := div_mul_cancel₀ C_num hN_ne
  calc ∑ t : Fin m, |q t - q' t|
      ≤ Real.sqrt (∑ t : Fin m, (lam t)⁻¹) * lamNorm lam (q - q') :=
        sum_abs_le_sqrt_sum_inv_mul_lamNorm hlam_pos (q - q')
    _ ≤ Real.sqrt (∑ t : Fin m, (lam t)⁻¹) * ((C_num / (1 - L)) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)
    _ = C_q / (N : ℝ) := by dsimp only [C_q]; ring

/-- Uniform $O(1 / N)$ perturbation bound for the Onsager reaction coefficient
$\beta^2 (\Delta^2 \Lambda (\mathbf{1} - \mathbf{q}))_s$ vs.
$\beta'^2 (\Delta^2 \Lambda' (\mathbf{1} - \mathbf{q}'))_s$. -/
theorem abs_onsager_coeff_cavity_sub_le {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam) (s : Fin m)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C_vs : ℝ, 0 ≤ C_vs ∧ ∀ {N : ℕ}, 0 < N →
      ∀ {lam' : Fin m → ℝ}, (∀ r, 0 < lam' r) → (∀ r, lam' r ≤ 1) →
      (∀ r, |lam r - lam' r| ≤ K / (N : ℝ)) →
      ∀ {β' : ℝ}, 0 ≤ β' → β' ≤ β → β - β' ≤ β / (N : ℝ) →
      β' < β₀ Δ2 lam' → ∀ (h : ℝ),
      |β ^ 2 * (Δ2 * Matrix.diagonal lam).mulVec (1 - mskFixedPoint Δ2 lam β h) s -
        β' ^ 2 * (Δ2 * Matrix.diagonal lam').mulVec (1 - mskFixedPoint Δ2 lam' β' h) s| ≤
        C_vs / (N : ℝ) := by
  obtain ⟨C_q, hCq_nn, hCq⟩ := sum_abs_mskFixedPoint_cavity_sub_le hΔ2 hΔ2_symm hlam hβ0 hβ hK
  let Dsum : ℝ := ∑ r : Fin m, Δ2 s r
  have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun r _ ↦ hΔ2 s r
  let C_vs : ℝ := 2 * β ^ 2 * Dsum + β ^ 2 * Dsum * K + β ^ 2 * Dsum * C_q
  refine ⟨C_vs, by positivity,
    fun {N} hN {lam'} hlam'_pos hlam'_le1 hlam'_diff {β'} hβ'0 hβ'le hβ_diff hβ'_lt h ↦ ?_⟩
  have hlam_pos : ∀ r, 0 < lam r := fun r ↦ ((isSpeciesWeights_iff.mp hlam).2.1 r).1
  obtain ⟨hq_mem, _⟩ := mskFixedPoint_spec hΔ2 hΔ2_symm hlam_pos hβ0 hβ h
  obtain ⟨hq'_mem, _⟩ := mskFixedPoint_spec hΔ2 hΔ2_symm hlam'_pos hβ'0 hβ'_lt h
  set q := mskFixedPoint Δ2 lam β h
  set q' := mskFixedPoint Δ2 lam' β' h
  set vs := (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s
  set vs' := (Δ2 * Matrix.diagonal lam').mulVec (1 - q') s
  have hq_diff := hCq hN hlam'_pos hlam'_diff hβ'0 hβ'le hβ_diff hβ'_lt h
  have hvs'_nn : 0 ≤ vs' := by
    dsimp only [vs']
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Pi.sub_apply, Pi.one_apply]
    exact Finset.sum_nonneg fun r _ ↦
      mul_nonneg (mul_nonneg (hΔ2 s r) (hlam'_pos r).le) (sub_nonneg.mpr (hq'_mem.2 r))
  have hvs'_le : vs' ≤ Dsum := by
    dsimp only [vs', Dsum]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Pi.sub_apply, Pi.one_apply]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h0 : 0 ≤ q' r := hq'_mem.1 r
    have h0_1 : q' r ≤ 1 := hq'_mem.2 r
    have h1 : 0 ≤ 1 - q' r := sub_nonneg.mpr h0_1
    have h2 : 1 - q' r ≤ 1 := by linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hlam'_le1 r) (hΔ2 s r)) h2 h1
      (mul_nonneg (hΔ2 s r) zero_le_one)).trans_eq (by ring)
  have ht1 : |(β ^ 2 - β' ^ 2) * vs'| ≤ (2 * β ^ 2 * Dsum) / (N : ℝ) := by
    have hβ_sq_diff : β ^ 2 - β' ^ 2 ≤ 2 * β ^ 2 / (N : ℝ) := by
      calc β ^ 2 - β' ^ 2 = (β - β') * (β + β') := by ring
        _ ≤ (β / (N : ℝ)) * (2 * β) :=
            mul_le_mul hβ_diff (by linarith) (by linarith) (by positivity)
        _ = 2 * β ^ 2 / (N : ℝ) := by ring
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hβ'0 hβ'le 2)),
      abs_of_nonneg hvs'_nn]
    calc (β ^ 2 - β' ^ 2) * vs'
        ≤ (2 * β ^ 2 / (N : ℝ)) * Dsum :=
          mul_le_mul hβ_sq_diff hvs'_le hvs'_nn (by positivity)
      _ = (2 * β ^ 2 * Dsum) / (N : ℝ) := by ring
  have hvs_diff : |vs - vs'| ≤ (Dsum * K + Dsum * C_q) / (N : ℝ) := by
    have hexp : vs - vs' = ∑ r : Fin m,
        (Δ2 s r * (lam r - lam' r) * (1 - q r) + Δ2 s r * lam' r * (q' r - q r)) := by
      dsimp only [vs, vs']
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Pi.sub_apply, Pi.one_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r : Fin m,
        |Δ2 s r * (lam r - lam' r) * (1 - q r) + Δ2 s r * lam' r * (q' r - q r)| ≤
          Δ2 s r * (K / (N : ℝ)) + Dsum * |q r - q' r| := fun r ↦ by
      have ha : |Δ2 s r * (lam r - lam' r) * (1 - q r)| ≤ Δ2 s r * (K / (N : ℝ)) := by
        have hqr0 : 0 ≤ q r := hq_mem.1 r
        have hqr1 : q r ≤ 1 := hq_mem.2 r
        rw [abs_mul, abs_mul, abs_of_nonneg (hΔ2 s r), abs_of_nonneg (sub_nonneg.mpr hqr1)]
        have h1mq : 1 - q r ≤ 1 := by linarith
        calc Δ2 s r * |lam r - lam' r| * (1 - q r)
            ≤ Δ2 s r * (K / (N : ℝ)) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hlam'_diff r) (hΔ2 s r)) h1mq
                (sub_nonneg.mpr hqr1) (mul_nonneg (hΔ2 s r) (div_nonneg hK (Nat.cast_nonneg N)))
          _ = Δ2 s r * (K / (N : ℝ)) := mul_one _
      have hb : |Δ2 s r * lam' r * (q' r - q r)| ≤ Dsum * |q r - q' r| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hΔ2 s r), abs_of_nonneg (hlam'_pos r).le,
          abs_sub_comm]
        have hDr : Δ2 s r ≤ Dsum :=
          Finset.single_le_sum (fun a _ ↦ hΔ2 s a) (Finset.mem_univ r)
        have hDl : Δ2 s r * lam' r ≤ Dsum :=
          (mul_le_mul hDr (hlam'_le1 r) (hlam'_pos r).le hDsum_nn).trans_eq (mul_one _)
        exact mul_le_mul_of_nonneg_right hDl (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add ha hb)
    calc ∑ r : Fin m, |Δ2 s r * (lam r - lam' r) * (1 - q r) + Δ2 s r * lam' r * (q' r - q r)|
        ≤ ∑ r : Fin m, (Δ2 s r * (K / (N : ℝ)) + Dsum * |q r - q' r|) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = Dsum * (K / (N : ℝ)) + Dsum * ∑ r : Fin m, |q r - q' r| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Dsum * (K / (N : ℝ)) + Dsum * (C_q / (N : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_diff hDsum_nn)
      _ = (Dsum * K + Dsum * C_q) / (N : ℝ) := by ring
  have hsplit : β ^ 2 * vs - β' ^ 2 * vs' = β ^ 2 * (vs - vs') + (β ^ 2 - β' ^ 2) * vs' := by ring
  rw [hsplit]
  calc |β ^ 2 * (vs - vs') + (β ^ 2 - β' ^ 2) * vs'|
      ≤ β ^ 2 * |vs - vs'| + |(β ^ 2 - β' ^ 2) * vs'| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    _ ≤ β ^ 2 * ((Dsum * K + Dsum * C_q) / (N : ℝ)) + (2 * β ^ 2 * Dsum) / (N : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hvs_diff (sq_nonneg β)) ht1
    _ = C_vs / (N : ℝ) := by dsimp only [C_vs]; ring

end EmpiricalWeightAndFixedPointPerturbation

end Papers.arxiv_2308_09099
