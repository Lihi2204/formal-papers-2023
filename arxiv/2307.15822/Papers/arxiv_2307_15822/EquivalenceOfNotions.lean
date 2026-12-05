module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2307_15822.InfiniteEnergy

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Equivalence of Different Notions of Universal Optimality

Formalizes Appendix B of Hardin and Tenpas, *Universally Optimal Periodic Configurations in the
Plane* (`arXiv:2307.15822v4`), establishing Fisher's thermodynamic limit over bounded
Jordan-measurable domains for finite-valued `d`-rapid-decay potentials, the `[0, ∞]` hard-core
counterexample at density `1`, the three-way equivalence between infinite-configuration optimality
of a lattice and periodic coset-representative optimality (over all sublattices or an infinite
scaling sequence), and the resulting universal optimality corollaries, all proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.fisherEnergyConstant`,
  `Papers.arxiv_2307_15822.basicfisherlemma`,
  `Papers.arxiv_2307_15822.fisherEnergyConstant_le_lowerEnergy`: Fisher's thermodynamic limit
  over bounded Jordan-measurable domains and lower bound on `lowerEnergy`.
* `Papers.arxiv_2307_15822.hardCorePotential`, `Papers.arxiv_2307_15822.ennrealConfigEnergy`,
  `Papers.arxiv_2307_15822.ennrealMinEnergyOn`,
  `Papers.arxiv_2307_15822.not_tendsto_fisher_hardCore`: `[0, ∞]` 1-D hard-core counterexample.
* `Papers.arxiv_2307_15822.defnequivalences`,
  `Papers.arxiv_2307_15822.isUniversallyOptimalLattice_iff_isInfiniteUniversallyOptimal`,
  `Papers.arxiv_2307_15822.isUniversallyOptimalLattice_of_infinite_scalings`: equivalence of
  infinite-configuration optimality and periodic coset-representative optimality for lattices.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

noncomputable section

open Filter MeasureTheory Module Submodule
open scoped ENNReal Pointwise Topology

/-! ### 1. Grid Subcube Packing, Jordan-Measurable Counting, and Fisher's Limit -/

section FisherLimit

/-- Fisher's thermodynamic limit constant `C_{f, d, ρ}` defined via cubes `[0, L]^d`. -/
def fisherEnergyConstant (d : ℕ) (f : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Filter.liminf (fun L : ℝ ↦ minEnergyOn f ⌊ρ * L ^ d⌋₊ (cube d L) / (ρ * L ^ d)) atTop

/-- Definitional unfolding of `fisherEnergyConstant`. -/
theorem fisherEnergyConstant_def (d : ℕ) (f : ℝ → ℝ) (ρ : ℝ) :
    fisherEnergyConstant d f ρ =
      Filter.liminf (fun L : ℝ ↦ minEnergyOn f ⌊ρ * L ^ d⌋₊ (cube d L) / (ρ * L ^ d)) atTop := rfl

private def pitchCell (d : ℕ) (P : ℝ) (a : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioc ((a i : ℝ) * P) (((a i : ℝ) + 1) * P)}

private def paddedCube (d : ℕ) (L₀ δ : ℝ) (a : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc ((a i : ℝ) * (L₀ + 2 * δ) + δ)
    ((a i : ℝ) * (L₀ + 2 * δ) + δ + L₀)}

private def cellIdx {d : ℕ} (P : ℝ) (y : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌈y i / P⌉ - 1

private lemma mem_pitchCell_cellIdx {d : ℕ} {P : ℝ} (hP : 0 < P)
    (y : EuclideanSpace ℝ (Fin d)) : y ∈ pitchCell d P (cellIdx P y) := fun i ↦ by
  simp only [cellIdx, Set.mem_Ioc, Int.cast_sub, Int.cast_one, sub_add_cancel]
  exact ⟨(lt_div_iff₀ hP).mp (by linarith [Int.ceil_lt_add_one (y i / P)]),
    (div_le_iff₀ hP).mp (Int.le_ceil (y i / P))⟩

private lemma cellIdx_eq_of_mem_pitchCell {d : ℕ} {P : ℝ} (hP : 0 < P)
    {a : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ pitchCell d P a) :
    cellIdx P y = a := by
  ext i; obtain ⟨h1, h2⟩ := hy i
  have hceil : ⌈y i / P⌉ = a i + 1 := Int.ceil_eq_iff.mpr
    (by push_cast; exact ⟨by linarith [(lt_div_iff₀ hP).mpr h1], (div_le_iff₀ hP).mpr h2⟩)
  simp [cellIdx, hceil]

private lemma pairwise_disjoint_pitchCell {d : ℕ} {P : ℝ} (hP : 0 < P) :
    Pairwise (fun a b : Fin d → ℤ ↦ Disjoint (pitchCell d P a) (pitchCell d P b)) :=
  fun _ _ hab ↦ Set.disjoint_left.mpr fun _ hya hyb ↦
    hab ((cellIdx_eq_of_mem_pitchCell hP hya).symm.trans (cellIdx_eq_of_mem_pitchCell hP hyb))

private lemma volume_pitchCell {d : ℕ} (P : ℝ) (a : Fin d → ℤ) :
    volume (pitchCell d P a) = ENNReal.ofReal P ^ d := by
  rw [pitchCell, volume_box_eq _ fun _ ↦ measurableSet_Ioc]
  simp [Real.volume_Ioc, show ∀ k : ℤ, ((k : ℝ) + 1) * P - (k : ℝ) * P = P from fun _ ↦ by ring]

private lemma paddedCube_subset_pitchCell {d : ℕ} {L₀ δ : ℝ} (hδ : 0 < δ) (a : Fin d → ℤ) :
    paddedCube d L₀ δ a ⊆ pitchCell d (L₀ + 2 * δ) a :=
  fun _ hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private lemma paddedCube_eq_vadd_cube {d : ℕ} (L₀ δ : ℝ) (a : Fin d → ℤ) :
    paddedCube d L₀ δ a =
      WithLp.toLp 2 (fun i : Fin d ↦ (a i : ℝ) * (L₀ + 2 * δ) + δ) +ᵥ cube d L₀ := by
  ext x; simp only [paddedCube, cube_def, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.neg_apply]
  exact forall_congr' fun _ ↦ ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma dist_paddedCube_ge {d : ℕ} {L₀ δ : ℝ} (hL₀ : 0 ≤ L₀) (hδ : 0 < δ)
    {a : Fin d → ℤ} {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ paddedCube d L₀ δ a) :
    δ * ‖a - cellIdx (L₀ + 2 * δ) y‖ ≤ ‖x - y‖ := by
  have hy := mem_pitchCell_cellIdx (by linarith : 0 < L₀ + 2 * δ) y
  let b := cellIdx (L₀ + 2 * δ) y
  rw [show δ * ‖a - b‖ ≤ ‖x - y‖ ↔ ‖a - b‖ ≤ ‖x - y‖ / δ from
    ⟨(le_div_iff₀' hδ).mpr, (le_div_iff₀' hδ).mp⟩,
    pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hδ.le)]
  intro i; rw [le_div_iff₀' hδ]
  refine le_trans ?_ (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i)
  change δ * ‖a i - b i‖ ≤ |x i - y i|; rw [Int.norm_eq_abs, Int.cast_sub]
  rcases lt_trichotomy (a i) (b i) with hlt | heq | hgt
  · have : (1 : ℝ) ≤ (b i : ℝ) - (a i : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ b i - a i)
    rw [abs_of_neg (by linarith), abs_sub_comm]
    exact (show δ * -((a i : ℝ) - (b i : ℝ)) ≤ y i - x i by nlinarith [(hx i).2, (hy i).1]).trans
      (le_abs_self _)
  · simp [heq]
  · have : (1 : ℝ) ≤ (a i : ℝ) - (b i : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ a i - b i)
    rw [abs_of_pos (by linarith)]
    exact (show δ * ((a i : ℝ) - (b i : ℝ)) ≤ x i - y i by nlinarith [(hx i).1, (hy i).2]).trans
      (le_abs_self _)

private lemma one_le_norm_of_ne_int {d : ℕ} {a b : Fin d → ℤ} (h : a ≠ b) : (1 : ℝ) ≤ ‖a - b‖ := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by by_contra! hall; exact h (funext hall)
  exact (show (1 : ℝ) ≤ ‖(a - b) i‖ by
    change (1 : ℝ) ≤ ‖a i - b i‖; rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)).trans (norm_le_pi_norm (a - b) i)

private lemma minEnergyOn_le_add_of_paddedCubes {d : ℕ} {f : ℝ → ℝ}
    (hf_nn : ∀ r ≥ 0, 0 ≤ f r) {s C R₀ : ℝ} (hs : (d : ℝ) < s) (hC : 0 < C) (hR₀ : 0 < R₀)
    (hdecay : ∀ r ≥ R₀, f (r ^ 2) ≤ C * r ^ (-s)) {L₀ δ : ℝ} (hL₀ : 0 ≤ L₀) (hδ : R₀ ≤ δ)
    (I : Finset (Fin d → ℤ)) (Z Y : Set (EuclideanSpace ℝ (Fin d))) (N n₀ : ℕ)
    (hZ : N = 0 ∨ Z.Nonempty) (hZY : Z ⊆ Y) (hIY : ∀ a ∈ I, paddedCube d L₀ δ a ⊆ Y)
    (hdisj : ∀ a ∈ I, Disjoint (pitchCell d (L₀ + 2 * δ) a) Z) :
    minEnergyOn f (N + I.card * n₀) Y ≤
      minEnergyOn f N Z + (I.card : ℝ) * minEnergyOn f n₀ (cube d L₀) +
        (C * (∑' z : Fin d → ℤ, ‖z‖ ^ (-s)) * δ ^ (-s)) *
          ((I.card : ℝ) * (n₀ : ℝ) ^ 2 + 2 * (N : ℝ) * (n₀ : ℝ)) := by
  classical
  have hδpos : 0 < δ := hR₀.trans_le hδ; have hPpos : 0 < L₀ + 2 * δ := by linarith
  have hsum_grid : Summable fun z : Fin d → ℤ ↦ ‖z‖ ^ (-s) :=
    TauCeti.summable_pi_int_norm_rpow (-s) (by simpa using neg_lt_neg hs)
  let Sgrid : ℝ := ∑' z : Fin d → ℤ, ‖z‖ ^ (-s)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ωZ, hωZ_mem, hωZ_lt⟩ := exists_config_near_minEnergyOn (f := f) hZ (half_pos hε)
  obtain ⟨ω₀, hω₀_mem, hω₀_lt⟩ := exists_config_near_minEnergyOn (f := f)
    (Or.inr ⟨0, zero_mem_cube d hL₀⟩) (show 0 < ε / (2 * ((I.card : ℝ) + 1)) by positivity)
  let ωc (a : Fin d → ℤ) (j : Fin n₀) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ (a i : ℝ) * (L₀ + 2 * δ) + δ) + ω₀ j
  have hωc_mem (a : Fin d → ℤ) (j : Fin n₀) : ωc a j ∈ paddedCube d L₀ δ a := by
    rw [paddedCube_eq_vadd_cube]; exact ⟨ω₀ j, hω₀_mem j, rfl⟩
  let e : (Fin N ⊕ (I × Fin n₀)) ≃ Fin (N + I.card * n₀) := Fintype.equivFinOfCardEq (by simp)
  let pt : Fin N ⊕ (I × Fin n₀) → EuclideanSpace ℝ (Fin d) := Sum.elim ωZ (fun p ↦ ωc p.1.1 p.2)
  let Ω : Fin (N + I.card * n₀) → EuclideanSpace ℝ (Fin d) := fun k ↦ pt (e.symm k)
  have hΩ_mem : ∀ k, Ω k ∈ Y := fun k ↦ by
    rcases hk : e.symm k with p | ⟨⟨a, ha⟩, j⟩
    · simpa [Ω, hk, pt] using hZY (hωZ_mem p)
    · simpa [Ω, hk, pt] using hIY a ha (hωc_mem a j)
  have hpair (a : Fin d → ℤ) (j : Fin n₀) (y : EuclideanSpace ℝ (Fin d))
      (hne : a ≠ cellIdx (L₀ + 2 * δ) y) :
      f (‖ωc a j - y‖ ^ 2) ≤ C * δ ^ (-s) * ‖a - cellIdx (L₀ + 2 * δ) y‖ ^ (-s) := by
    have hnorm := dist_paddedCube_ge hL₀ hδpos (hωc_mem a j) (y := y)
    have hR : R₀ ≤ δ * ‖a - cellIdx (L₀ + 2 * δ) y‖ :=
      hδ.trans (le_mul_of_one_le_right hδpos.le (one_le_norm_of_ne_int hne))
    exact (hdecay _ (hR.trans hnorm)).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hR₀.trans_le hR) hnorm (by linarith)) hC.le).trans_eq
      (by rw [Real.mul_rpow hδpos.le (norm_nonneg _), mul_assoc]))
  have hdecomp : configEnergy f Ω = configEnergy f ωZ +
      2 * (∑ p : Fin N, ∑ q : I × Fin n₀, f (‖ωZ p - ωc q.1.1 q.2‖ ^ 2)) +
      (∑ q : I × Fin n₀, ∑ r : I × Fin n₀,
        if r = q then 0 else f (‖ωc q.1.1 q.2 - ωc r.1.1 r.2‖ ^ 2)) := by
    rw [configEnergy_def, configEnergy_def]; simp_rw [sum_erase_eq_sum_ite]; rw [← e.sum_comp]
    have hstep (u : Fin N ⊕ (I × Fin n₀)) : (∑ j : Fin (N + I.card * n₀),
        if j = e u then 0 else f (‖Ω (e u) - Ω j‖ ^ 2)) =
        ∑ v : Fin N ⊕ (I × Fin n₀), if v = u then 0 else f (‖pt u - pt v‖ ^ 2) := by
      rw [← e.sum_comp]; exact Fintype.sum_congr _ _ fun v ↦ by simp [Ω]
    simp_rw [hstep, Fintype.sum_sum_type, pt, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, ite_false, Finset.sum_add_distrib]
    have hsym : ∑ q : I × Fin n₀, ∑ p : Fin N, f (‖ωc q.1.1 q.2 - ωZ p‖ ^ 2) =
        ∑ p : Fin N, ∑ q : I × Fin n₀, f (‖ωZ p - ωc q.1.1 q.2‖ ^ 2) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [norm_sub_rev])
    rw [hsym]; ring
  have hsum_inj {α : Type} [DecidableEq α] (g : α → Fin d → ℤ) (hg : Function.Injective g)
      (T : Finset α) : ∑ x ∈ T, ‖g x‖ ^ (-s) ≤ Sgrid := by
    rw [← Finset.sum_image (f := fun z : Fin d → ℤ ↦ ‖z‖ ^ (-s)) (fun _ _ _ _ h ↦ hg h)]
    exact hsum_grid.sum_le_tsum _ fun z _ ↦ Real.rpow_nonneg (norm_nonneg z) _
  have hcross_Z : ∑ p : Fin N, ∑ q : I × Fin n₀, f (‖ωZ p - ωc q.1.1 q.2‖ ^ 2) ≤
      (N : ℝ) * (n₀ : ℝ) * (C * Sgrid * δ ^ (-s)) := by
    have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
      (Fintype.sum_prod_type (fun q : I × Fin n₀ ↦ f (‖ωZ p - ωc q.1.1 q.2‖ ^ 2))).trans_le <|
        Finset.sum_le_sum fun (a : I) (_ : a ∈ Finset.univ) ↦
          Finset.sum_le_sum fun (j : Fin n₀) (_ : j ∈ Finset.univ) ↦
            (by rw [norm_sub_rev] : f (‖ωZ p - ωc a.1 j‖ ^ 2) = _).trans_le
              (hpair a.1 j (ωZ p) fun heq ↦ Set.disjoint_left.mp (hdisj a.1 a.2)
                (heq ▸ mem_pitchCell_cellIdx hPpos (ωZ p)) (hωZ_mem p))
    exact h1.trans <| (Finset.sum_le_sum fun p _ ↦ by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hsum_inj (fun a : I ↦ a.1 - cellIdx (L₀ + 2 * δ) (ωZ p))
          (fun _ _ h ↦ Subtype.ext (sub_left_inj.mp h)) Finset.univ) (by positivity))
        (Nat.cast_nonneg _)).trans_eq (by simp; ring)
  have hcube_tot : (∑ q : I × Fin n₀, ∑ r : I × Fin n₀,
      if r = q then 0 else f (‖ωc q.1.1 q.2 - ωc r.1.1 r.2‖ ^ 2)) ≤
      (I.card : ℝ) * configEnergy f ω₀ + (I.card : ℝ) * (n₀ : ℝ) ^ 2 * (C * Sgrid * δ ^ (-s)) := by
    have hsplit (a : I) (i : Fin n₀) : (∑ b : I, ∑ j : Fin n₀,
        if (b, j) = (a, i) then 0 else f (‖ωc a.1 i - ωc b.1 j‖ ^ 2)) =
        (∑ j : Fin n₀, if j = i then 0 else f (‖ω₀ i - ω₀ j‖ ^ 2)) +
        ∑ b ∈ Finset.univ.erase a, ∑ j : Fin n₀, f (‖ωc a.1 i - ωc b.1 j‖ ^ 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp [ωc])
        (Finset.sum_congr rfl fun _ hb ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp [(Finset.mem_erase.mp hb).1])
    simp_rw [Fintype.sum_prod_type, hsplit, Finset.sum_add_distrib]
    have hdiag : (∑ _a : I, ∑ i : Fin n₀, ∑ j : Fin n₀,
        if j = i then 0 else f (‖ω₀ i - ω₀ j‖ ^ 2)) = (I.card : ℝ) * configEnergy f ω₀ := by
      simp_rw [← sum_erase_eq_sum_ite, ← configEnergy_def, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul]
    rw [hdiag]; refine add_le_add le_rfl ?_
    have h2 := Finset.sum_le_sum fun (a : I) (_ : a ∈ Finset.univ) ↦
      Finset.sum_le_sum fun (i : Fin n₀) (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun (b : I) (hb : b ∈ Finset.univ.erase a) ↦
          Finset.sum_le_sum fun (j : Fin n₀) (_ : j ∈ Finset.univ) ↦ by
            have hcb := cellIdx_eq_of_mem_pitchCell hPpos
              (paddedCube_subset_pitchCell hδpos b.1 (hωc_mem b.1 j))
            exact (hpair a.1 i (ωc b.1 j) (hcb.symm ▸ fun heq ↦
              (Finset.mem_erase.mp hb).1 (Subtype.ext heq.symm))).trans_eq (by rw [hcb])
    exact h2.trans <| (Finset.sum_le_sum fun a _ ↦ by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hsum_inj (fun b : I ↦ a.1 - b.1) (fun _ _ h ↦ Subtype.ext (sub_right_inj.mp h))
          (Finset.univ.erase a)) (by positivity)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)).trans_eq (by simp; ring)
  have hI_lt : (I.card : ℝ) * configEnergy f ω₀ ≤
      (I.card : ℝ) * minEnergyOn f n₀ (cube d L₀) + ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hω₀_lt.le (Nat.cast_nonneg I.card)
    have hdiv : (I.card : ℝ) * (ε / (2 * ((I.card : ℝ) + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) I.card]
    linarith
  linarith [minEnergyOn_le_configEnergy hf_nn hΩ_mem, hdecomp, hcross_Z, hcube_tot, hωZ_lt, hI_lt]

private def cellSet (d : ℕ) (P : ℝ) (X : Set (EuclideanSpace ℝ (Fin d))) : Set (Fin d → ℤ) :=
  {a | pitchCell d P a ⊆ X}

private lemma cellSet_finite {d : ℕ} {P : ℝ} (hP : 0 < P)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Bornology.IsBounded X) : (cellSet d P X).Finite := by
  obtain ⟨R, _, hR⟩ := hX.subset_ball_lt 0 0; let M : ℤ := ⌈R / P⌉ + 1
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-M) M).subset fun a ha i _ ↦ ?_
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ ((a j : ℝ) + 1) * P)
  have hcoord : |((a i : ℝ) + 1) * P| < R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i : |u i| ≤ ‖u‖).trans_lt
      (by simpa [Metric.mem_ball, dist_zero_right] using hR (ha fun j ↦ ⟨by nlinarith, le_rfl⟩))
  rw [abs_mul, abs_of_pos hP] at hcoord
  have hdiv := abs_lt.mp ((lt_div_iff₀ hP).mpr hcoord)
  have hceil : R / P ≤ (⌈R / P⌉ : ℝ) := Int.le_ceil _
  exact ⟨by exact_mod_cast (show -(M : ℝ) ≤ (a i : ℝ) by simp only [M]; push_cast; linarith),
    by exact_mod_cast (show (a i : ℝ) ≤ (M : ℝ) by simp only [M]; push_cast; linarith)⟩

private lemma card_cellSet_le {d : ℕ} {P : ℝ} (hP : 0 < P)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Bornology.IsBounded X) :
    (Nat.card (cellSet d P X) : ℝ) * P ^ d ≤ (volume X).toReal := by
  classical
  have hfin := cellSet_finite hP hX; let I := hfin.toFinset
  have hmeas (a : Fin d → ℤ) : MeasurableSet (pitchCell d P a) := by
    rw [show pitchCell d P a = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Set.Ioc ((a i : ℝ) * P) (((a i : ℝ) + 1) * P) by ext x; simp [pitchCell]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hle : (I.card : ENNReal) * ENNReal.ofReal P ^ d ≤ volume X :=
    (by simp [volume_pitchCell] : _ = ∑ a ∈ I, volume (pitchCell d P a)).trans_le <|
      (measure_biUnion_finset (fun _ _ _ _ hab ↦ pairwise_disjoint_pitchCell hP hab)
        fun a _ ↦ hmeas a).symm.trans_le (measure_mono fun _ hx ↦ by
          obtain ⟨_, ha, hxa⟩ := Set.mem_iUnion₂.mp hx; exact (hfin.mem_toFinset.mp ha) hxa)
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hP.le] using
    ENNReal.toReal_mono hX.measure_lt_top.ne hle

private lemma tendsto_card_cellSet_smul {d : ℕ} (hd : 1 ≤ d) {P : ℝ} (hP : 0 < P)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_bdd : Bornology.IsBounded S)
    (hS_fr : volume (frontier S) = 0) :
    Tendsto (fun t : ℝ ↦ (Nat.card (cellSet d P (t • S)) : ℝ) / t ^ d) atTop
      (nhds ((volume S).toReal / P ^ d)) := by
  classical
  have hSc_ne : Sᶜ.Nonempty := by
    obtain ⟨R, _, hR⟩ := hS_bdd.subset_ball_lt 0 0
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ R + 1)
    refine ⟨w, fun hmem ↦ ?_⟩
    have hlt : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hmem
    have hle : |R + 1| ≤ ‖w‖ := by simpa [w, Real.norm_eq_abs] using PiLp.norm_apply_le w ⟨0, hd⟩
    linarith [le_abs_self (R + 1)]
  have hvol_int : volume (interior S) = volume S := le_antisymm (measure_mono interior_subset) <|
    (measure_mono (show S ⊆ interior S ∪ frontier S from fun x hx ↦
      if h : x ∈ interior S then Or.inl h else Or.inr ⟨subset_closure hx, h⟩)).trans
      ((measure_union_le _ _).trans_eq (by rw [hS_fr, add_zero]))
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {x ∈ interior S | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x Sᶜ}
  have hK_union : (⋃ n : ℕ, K n) = interior S := by
    ext x; simp only [Set.mem_iUnion, K, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, hx, hn.le.trans ((Metric.le_infDist hSc_ne).mpr fun z hz ↦ ?_)⟩
    by_contra! hlt; exact hz (interior_subset (hball (Metric.mem_ball'.mpr hlt)))
  have hvol_K_lim : Tendsto (fun n : ℕ ↦ (volume (K n)).toReal) atTop (nhds (volume S).toReal) := by
    have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := volume) (s := K)
      fun _ _ hmn _ ⟨h1, h2⟩ ↦
        ⟨h1, le_trans (one_div_le_one_div_of_le (by positivity) (by gcongr)) h2⟩
    rw [hK_union, hvol_int] at ht
    exact (ENNReal.continuousAt_toReal hS_bdd.measure_lt_top.ne).tendsto.comp ht
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨n, hn⟩ := (hvol_K_lim.eventually
    (Ioi_mem_nhds (sub_lt_self (volume S).toReal (mul_pos hη (pow_pos hP d))))).exists
  refine ⟨max 1 (P * √(d : ℝ) * ((n : ℝ) + 1) + 1), fun t ht ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have ht_big : P * √(d : ℝ) * ((n : ℝ) + 1) < t := by linarith [(le_max_right _ _).trans ht]
  have hupper : (Nat.card (cellSet d P (t • S)) : ℝ) / t ^ d ≤ (volume S).toReal / P ^ d := by
    have h1 := card_cellSet_le hP (hS_bdd.smul₀ t); rw [volume_smul_toReal ht0.le] at h1
    rw [div_le_div_iff₀ (pow_pos ht0 d) (pow_pos hP d)]; linarith
  have hfin := cellSet_finite hP (hS_bdd.smul₀ t); let I := hfin.toFinset
  have hsub : t • K n ⊆ ⋃ a ∈ I, pitchCell d P a := by
    rintro _ ⟨x₀, hx₀, rfl⟩
    let a := cellIdx P (t • x₀); have hmem_a := mem_pitchCell_cellIdx hP (t • x₀)
    refine Set.mem_iUnion₂.mpr ⟨a, hfin.mem_toFinset.mpr fun z hz ↦ ?_, hmem_a⟩
    have hnorm : ‖t • x₀ - z‖ ≤ P * √(d : ℝ) := by
      have hsq : ‖t • x₀ - z‖ ^ 2 ≤ (P * √(d : ℝ)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        exact (Finset.sum_le_sum (g := fun _ ↦ P ^ 2) fun i _ ↦ by
          have habs : |(t • x₀ - z) i| ≤ P := by
            simp only [PiLp.sub_apply, abs_le]
            constructor <;> linarith [(hmem_a i).1, (hmem_a i).2, (hz i).1, (hz i).2]
          nlinarith [sq_abs ((t • x₀ - z) i), abs_nonneg ((t • x₀ - z) i)]).trans_eq
          (by simp [mul_comm])
      have : 0 ≤ P * √(d : ℝ) := by positivity
      nlinarith [norm_nonneg (t • x₀ - z)]
    have hdist : dist x₀ (t⁻¹ • z) < 1 / ((n : ℝ) + 1) := by
      rw [dist_eq_norm, show x₀ - t⁻¹ • z = t⁻¹ • (t • x₀ - z) by
        rw [smul_sub, inv_smul_smul₀ ht0.ne'], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
      exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr ht0.le)).trans_lt (by
        rw [inv_mul_eq_div, div_lt_div_iff₀ ht0 (by positivity), one_mul]; exact ht_big)
    have htz_mem : t⁻¹ • z ∈ S := by
      by_contra hnot; linarith [Metric.infDist_le_dist_of_mem (x := x₀) (s := Sᶜ) hnot, hx₀.2]
    exact ⟨t⁻¹ • z, htz_mem, smul_inv_smul₀ ht0.ne' z⟩
  have hle_m : volume (t • K n) ≤ (I.card : ℝ≥0∞) * ENNReal.ofReal P ^ d :=
    (measure_mono hsub).trans ((measure_biUnion_finset_le I (pitchCell d P)).trans_eq
      (by simp [volume_pitchCell]))
  have hreal_le := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hle_m
  rw [volume_smul_toReal ht0.le, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hP.le, ← Set.ncard_eq_toFinset_card _ hfin,
    ← Nat.card_coe_set_eq] at hreal_le
  have hlower : (volume S).toReal / P ^ d - η < (Nat.card (cellSet d P (t • S)) : ℝ) / t ^ d := by
    have h1 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hn (pow_pos ht0 d)) hreal_le
    rw [lt_div_iff₀ (pow_pos ht0 d)]
    have : ((volume S).toReal / P ^ d - η) * t ^ d * P ^ d =
        t ^ d * ((volume S).toReal - η * P ^ d) := by field_simp
    exact lt_of_mul_lt_mul_right (by linarith) (pow_pos hP d).le
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma isBoundedUnder_cube_energy {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsRapidDecay d f) {ρ : ℝ} (hρ : 0 < ρ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun L : ℝ ↦ minEnergyOn f ⌊ρ * L ^ d⌋₊ (cube d L) / (ρ * L ^ d)) ∧
    IsBoundedUnder (· ≥ ·) atTop
      (fun L : ℝ ↦ minEnergyOn f ⌊ρ * L ^ d⌋₊ (cube d L) / (ρ * L ^ d)) := by
  classical
  obtain ⟨hf_nn, s, hs, C, hC, R₀, hR₀, hdecay⟩ := hf
  refine ⟨?_, ⟨0, Filter.eventually_map.mpr (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact div_nonneg (minEnergyOn_nonneg hf_nn _ _) (mul_pos hρ (pow_pos hL d)).le)⟩⟩
  let P : ℝ := 1 + 2 * R₀; have hP : 0 < P := by positivity
  let n₀ : ℕ := ⌈2 * ρ * P ^ d⌉₊; let Sgrid : ℝ := ∑' z : Fin d → ℤ, ‖z‖ ^ (-s)
  refine ⟨(minEnergyOn f n₀ (cube d 1) + (n₀ : ℝ) ^ 2 * (C * Sgrid * R₀ ^ (-s))) / (ρ * P ^ d),
    Filter.eventually_map.mpr ?_⟩
  have hlim := tendsto_card_cellSet_smul hd hP (isBounded_cube d 1)
    (Convex.addHaar_frontier volume (convex_cube d 1))
  rw [volume_cube_toReal d zero_le_one, one_pow] at hlim
  filter_upwards [hlim.eventually (Ioi_mem_nhds (show 1 / (2 * P ^ d) < 1 / P ^ d by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hP d])),
    eventually_gt_atTop (0 : ℝ)] with L hcard_gt hLpos
  rw [show L • cube d 1 = cube d L by simpa using cube_smul_eq d hLpos (L := 1)] at hcard_gt
  have hfin := cellSet_finite hP (isBounded_cube d L); let I := hfin.toFinset
  have hI_card : Nat.card (cellSet d P (cube d L)) = I.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  have hI_ge : L ^ d / (2 * P ^ d) < (I.card : ℝ) := by
    rw [hI_card, lt_div_iff₀ (pow_pos hLpos d)] at hcard_gt
    exact (by ring : L ^ d / (2 * P ^ d) = 1 / (2 * P ^ d) * L ^ d).trans_lt hcard_gt
  have hI_le : (I.card : ℝ) * P ^ d ≤ L ^ d := by
    simpa [hI_card, volume_cube_toReal d hLpos.le] using card_cellSet_le hP (isBounded_cube d L)
  have hfloor_le : ⌊ρ * L ^ d⌋₊ ≤ I.card * n₀ := Nat.floor_le_of_le <| by
    rw [Nat.cast_mul, show ρ * L ^ d = (L ^ d / (2 * P ^ d)) * (2 * ρ * P ^ d) by field_simp]
    exact mul_le_mul hI_ge.le (Nat.le_ceil _) (by positivity) (Nat.cast_nonneg _)
  have hpack := minEnergyOn_le_add_of_paddedCubes hf_nn hs hC hR₀ hdecay
    zero_le_one le_rfl I ∅ (cube d L) 0 n₀ (Or.inl rfl) (Set.empty_subset _)
    (fun a ha ↦ (paddedCube_subset_pitchCell hR₀ a).trans (hfin.mem_toFinset.mp ha))
    (fun _ _ ↦ Set.disjoint_empty _)
  simp only [zero_add, minEnergyOn_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hpack
  have hnn : 0 ≤ minEnergyOn f n₀ (cube d 1) + (n₀ : ℝ) ^ 2 * (C * Sgrid * R₀ ^ (-s)) := by
    have := minEnergyOn_nonneg hf_nn n₀ (cube d 1)
    have : 0 ≤ Sgrid := tsum_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) _
    positivity
  rw [div_le_iff₀ (mul_pos hρ (pow_pos hLpos d))]
  exact ((show minEnergyOn f ⌊ρ * L ^ d⌋₊ (cube d L) ≤ _ by
    linarith [(minEnergyOn_mono_points hf_nn hfloor_le (cube d L)).trans hpack]).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hP d)).mpr hI_le) hnn)).trans_eq
    (by field_simp)

private lemma tendsto_floor_div_self {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun L : ℝ ↦ (⌊ρ * L ^ d⌋₊ : ℝ) / (ρ * L ^ d)) atTop (nhds 1) := by
  have hlo : Tendsto (fun L : ℝ ↦ 1 - 1 / (ρ * L ^ d)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Tendsto.const_mul_atTop hρ (tendsto_pow_atTop (Nat.ne_zero_of_lt hd))))
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        rw [show 1 - 1 / (ρ * L ^ d) = (ρ * L ^ d - 1) / (ρ * L ^ d) by field_simp,
          div_le_div_iff_of_pos_right (mul_pos hρ (pow_pos hL d))]
        exact (Nat.sub_one_lt_floor (ρ * L ^ d)).le)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        exact (div_le_one (mul_pos hρ (pow_pos hL d))).mpr (Nat.floor_le (by positivity)))

private lemma tendsto_ceil_div_self {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ ↦ (⌈c * L ^ d⌉₊ : ℝ) / (c * L ^ d)) atTop (nhds 1) := by
  have hhi : Tendsto (fun L : ℝ ↦ 1 + 1 / (c * L ^ d)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Tendsto.const_mul_atTop hc (tendsto_pow_atTop (Nat.ne_zero_of_lt hd))))
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        exact (one_le_div (mul_pos hc (pow_pos hL d))).mpr (Nat.le_ceil _))
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        rw [show 1 + 1 / (c * L ^ d) = (c * L ^ d + 1) / (c * L ^ d) by field_simp,
          div_le_div_iff_of_pos_right (mul_pos hc (pow_pos hL d))]
        exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ c * L ^ d)).le)

private lemma exists_pos_of_eventually_nhds_zero {P : ℝ → Prop} (h : ∀ᶠ ε in nhds (0 : ℝ), P ε) :
    ∃ ε > 0, P ε := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨δ / 2, half_pos hδ,
    hsub (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)⟩

private lemma tendsto_N_div_pow_of_dens {d : ℕ} {ρ v : ℝ} (hv : 0 < v) {N : ℕ → ℕ} {ℓ : ℕ → ℝ}
    (hℓ : Tendsto ℓ atTop atTop)
    (hdens : Tendsto (fun k ↦ (N k : ℝ) / (ℓ k ^ d * v)) atTop (nhds ρ)) :
    Tendsto (fun k ↦ (N k : ℝ) / ℓ k ^ d) atTop (nhds (ρ * v)) :=
  (hdens.mul_const v).congr' (by
    filter_upwards [hℓ.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    field_simp [hv.ne', (pow_pos hk d).ne'])

private lemma basicfisherlemma_upper {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    {ρ : ℝ} (hρ : 0 < ρ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_fr : volume (frontier Ω) = 0) (hΩ_pos : 0 < volume Ω)
    {N : ℕ → ℕ} {ℓ : ℕ → ℝ} (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hdens : Tendsto (fun k ↦ (N k : ℝ) / (ℓ k ^ d * (volume Ω).toReal)) atTop (nhds ρ))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, minEnergyOn f (N k) (ℓ k • Ω) / (N k : ℝ) <
      fisherEnergyConstant d f ρ + η := by
  classical
  obtain ⟨hf_nn, s, hs, C, hC, R₀, hR₀, hdecay⟩ := hf
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hΩ_pos.ne' hΩ_bdd.measure_lt_top.ne
  have hΩ_ne : Ω.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hΩ_pos
  let CF := fisherEnergyConstant d f ρ; let Sgrid : ℝ := ∑' z : Fin d → ℤ, ‖z‖ ^ (-s)
  have hSgrid_nn : 0 ≤ Sgrid := tsum_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) _
  let g_eps : ℝ → ℝ := fun ε ↦ (1 + 2 * ε) ^ d * (CF + ε) + 2 * ((1 + 2 * ε) ^ d - 1) * f 0
  obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε > 0, g_eps ε < CF + η := exists_pos_of_eventually_nhds_zero <|
    (show Continuous g_eps by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (by simp only [g_eps]; ring_nf; linarith))
  have hbu := isBoundedUnder_cube_energy hd ⟨hf_nn, s, hs, C, hC, R₀, hR₀, hdecay⟩ hρ
  have hfreq : ∃ᶠ L in atTop, minEnergyOn f ⌊ρ * L ^ d⌋₊ (cube d L) / (ρ * L ^ d) < CF + ε :=
    frequently_lt_of_liminf_lt hbu.1.isCoboundedUnder_ge (lt_add_of_pos_right CF hε_pos)
  let hL_expr (L₀ : ℝ) : ℝ :=
    let n₀ := ⌊ρ * L₀ ^ d⌋₊; let lam := (n₀ : ℝ) / ((1 + 2 * ε) ^ d * ρ * L₀ ^ d)
    lam⁻¹ * ((ρ * L₀ ^ d / (n₀ : ℝ)) * (CF + ε) + (n₀ : ℝ) * C * Sgrid * (ε * L₀) ^ (-s)) +
      2 * (lam⁻¹ - 1) * f 0
  have hL_tendsto : Tendsto hL_expr atTop (nhds (g_eps ε)) := by
    have hfl := tendsto_floor_div_self hd hρ
    have hinv_lam : Tendsto (fun L₀ : ℝ ↦ ((⌊ρ * L₀ ^ d⌋₊ : ℝ) /
        ((1 + 2 * ε) ^ d * ρ * L₀ ^ d))⁻¹) atTop (nhds ((1 + 2 * ε) ^ d)) := by
      have h1 : Tendsto (fun L₀ : ℝ ↦ (⌊ρ * L₀ ^ d⌋₊ : ℝ) / ((1 + 2 * ε) ^ d * ρ * L₀ ^ d))
          atTop (nhds (1 / (1 + 2 * ε) ^ d)) :=
        (hfl.div_const ((1 + 2 * ε) ^ d)).congr fun _ ↦ by ring
      simpa [one_div] using h1.inv₀ (by positivity)
    have hinv_fl : Tendsto (fun L₀ : ℝ ↦ ρ * L₀ ^ d / (⌊ρ * L₀ ^ d⌋₊ : ℝ)) atTop (nhds 1) := by
      simpa [inv_div] using hfl.inv₀ one_ne_zero
    have htail : Tendsto (fun L₀ : ℝ ↦ (⌊ρ * L₀ ^ d⌋₊ : ℝ) * C * Sgrid * (ε * L₀) ^ (-s))
        atTop (nhds 0) := by
      have hrpow : Tendsto (fun L₀ : ℝ ↦ L₀ ^ ((d : ℝ) - s)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -((d : ℝ) - s))).congr fun _ ↦ by ring_nf
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hrpow.const_mul (ρ * C * Sgrid * ε ^ (-s)))
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL₀
            have := Real.rpow_nonneg (mul_pos hε_pos hL₀).le (-s); positivity)
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL₀
            rw [Real.mul_rpow hε_pos.le hL₀.le,
              show (ρ * C * Sgrid * ε ^ (-s)) * L₀ ^ ((d : ℝ) - s) =
                (ρ * L₀ ^ d) * C * Sgrid * (ε ^ (-s) * L₀ ^ (-s)) by
                rw [sub_eq_add_neg, Real.rpow_add hL₀, Real.rpow_natCast]; ring]
            have : 0 ≤ C * Sgrid * (ε ^ (-s) * L₀ ^ (-s)) := by
              have := Real.rpow_nonneg hε_pos.le (-s); have := Real.rpow_nonneg hL₀.le (-s)
              positivity
            nlinarith [Nat.floor_le (by positivity : 0 ≤ ρ * L₀ ^ d)])
    simpa [hL_expr, g_eps] using (hinv_lam.mul ((hinv_fl.mul_const (CF + ε)).add htail)).add
      (((hinv_lam.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 2).mul_const (f 0))
  have hpow_at := Tendsto.const_mul_atTop hρ (tendsto_pow_atTop (Nat.ne_zero_of_lt hd))
  obtain ⟨L₀, hu_lt, hR_le, h2, hL_lt⟩ := (hfreq.and_eventually
    ((eventually_ge_atTop (R₀ / ε)).and ((hpow_at.eventually (eventually_ge_atTop (1 : ℝ))).and
      (hL_tendsto.eventually (Iio_mem_nhds hε_lt))))).exists
  have hn₀_pos : 1 ≤ ⌊ρ * L₀ ^ d⌋₊ := Nat.le_floor (by simpa using h2)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (div_pos hR₀ hε_pos) hR_le
  let δ : ℝ := ε * L₀; have hδ_ge : R₀ ≤ δ := by simpa [δ] using (div_le_iff₀' hε_pos).mp hR_le
  have hδ_pos : 0 < δ := hR₀.trans_le hδ_ge
  let P : ℝ := L₀ + 2 * δ; have hP_eq : P = L₀ * (1 + 2 * ε) := by simp [P, δ]; ring
  have hP_pos : 0 < P := by positivity
  let n₀ : ℕ := ⌊ρ * L₀ ^ d⌋₊; have hn₀_rpos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀_pos
  let lam : ℝ := (n₀ : ℝ) / ((1 + 2 * ε) ^ d * ρ * L₀ ^ d); have hlam_pos : 0 < lam := by positivity
  have hlam_lt_one : lam < 1 := by
    rw [show lam = ((n₀ : ℝ) / (ρ * L₀ ^ d)) / (1 + 2 * ε) ^ d by simp [lam]; ring,
      div_lt_one (by positivity)]
    exact ((div_le_one (mul_pos hρ (pow_pos hL₀_pos d))).mpr
      (Nat.floor_le (by positivity))).trans_lt (one_lt_pow₀ (by linarith) (Nat.ne_zero_of_lt hd))
  let M : ℕ → ℕ := fun k ↦ Nat.card (cellSet d P (ℓ k • Ω))
  have hM_ratio := (tendsto_card_cellSet_smul hd hP_pos hΩ_bdd hΩ_fr).comp hℓ
  have hN_ratio := tendsto_N_div_pow_of_dens hvol_pos hℓ hdens
  have hN'_ratio : Tendsto (fun k ↦ ((M k * n₀ : ℕ) : ℝ) / (N k : ℝ)) atTop (nhds lam) := by
    have h1 := (hM_ratio.mul_const (n₀ : ℝ)).div hN_ratio (mul_pos hρ hvol_pos).ne'
    rw [show (volume Ω).toReal / P ^ d * (n₀ : ℝ) / (ρ * (volume Ω).toReal) = lam by
      simp only [lam, hP_eq, mul_pow]; field_simp [hvol_pos.ne']] at h1
    refine h1.congr' ?_; filter_upwards [hℓ.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    dsimp only [Pi.div_apply, Function.comp_apply, M]; rw [Nat.cast_mul]
    field_simp [(pow_pos hk d).ne']
  have hN'_real : Tendsto (fun k ↦ ((M k * n₀ : ℕ) : ℝ)) atTop atTop :=
    (Tendsto.atTop_mul_pos hlam_pos (tendsto_natCast_atTop_atTop.comp hN) hN'_ratio).congr' (by
      filter_upwards [hN.eventually (eventually_ge_atTop 1)] with k hk
      dsimp only [Function.comp_apply]; field_simp [(Nat.cast_pos.mpr hk : (0 : ℝ) < N k).ne'])
  have hinv_ratio : Tendsto (fun k ↦ (N k : ℝ) / ((M k * n₀ : ℕ) : ℝ)) atTop (nhds lam⁻¹) :=
    (hN'_ratio.inv₀ hlam_pos.ne').congr fun _ ↦ inv_div _ _
  let B : ℝ := minEnergyOn f n₀ (cube d L₀) / (n₀ : ℝ) + (n₀ : ℝ) * C * Sgrid * δ ^ (-s)
  have hB_le : B ≤ (ρ * L₀ ^ d / (n₀ : ℝ)) * (CF + ε) + (n₀ : ℝ) * C * Sgrid * (ε * L₀) ^ (-s) := by
    have : minEnergyOn f n₀ (cube d L₀) / (n₀ : ℝ) ≤ (ρ * L₀ ^ d / (n₀ : ℝ)) * (CF + ε) := by
      rw [show (ρ * L₀ ^ d / (n₀ : ℝ)) * (CF + ε) = ((CF + ε) * (ρ * L₀ ^ d)) / (n₀ : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        ((div_lt_iff₀ (mul_pos hρ (pow_pos hL₀_pos d))).mp hu_lt).le hn₀_rpos.le
    simp only [B, δ]; linarith
  have hRHS_lim := (hinv_ratio.mul_const B).add
    (((hinv_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 2).mul_const (f 0))
  have hRHS_lt : lam⁻¹ * B + 2 * (lam⁻¹ - 1) * f 0 < CF + η := by
    have := mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr hlam_pos.le)
    change lam⁻¹ * _ + 2 * (lam⁻¹ - 1) * f 0 < CF + η at hL_lt; linarith
  filter_upwards [hN'_ratio.eventually (Iio_mem_nhds hlam_lt_one),
    hN'_real.eventually (eventually_ge_atTop (1 : ℝ)), hN.eventually (eventually_ge_atTop 1),
    hRHS_lim.eventually (Iio_mem_nhds hRHS_lt)] with k hratio hN'1 hN1 hRHS
  have hNpos : (0 : ℝ) < N k := Nat.cast_pos.mpr hN1
  have hN'_le_N : M k * n₀ ≤ N k := by exact_mod_cast ((div_lt_one hNpos).mp hratio).le
  have hN'_pos : 1 ≤ M k * n₀ := by exact_mod_cast hN'1
  have hfin := cellSet_finite hP_pos (hΩ_bdd.smul₀ (ℓ k)); let I := hfin.toFinset
  have hI_card : I.card = M k := by
    simp only [M, I, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  have hpack := minEnergyOn_le_add_of_paddedCubes hf_nn hs hC hR₀ hdecay
    hL₀_pos.le hδ_ge I ∅ (ℓ k • Ω) 0 n₀ (Or.inl rfl) (Set.empty_subset _)
    (fun a ha ↦ (paddedCube_subset_pitchCell hδ_pos a).trans (hfin.mem_toFinset.mp ha))
    (fun _ _ ↦ Set.disjoint_empty _)
  simp only [zero_add, minEnergyOn_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, hI_card]
    at hpack
  have hpack_div : minEnergyOn f (M k * n₀) (ℓ k • Ω) / ((M k * n₀ : ℕ) : ℝ) ≤ B := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN'_pos)]
    have : B * ((M k * n₀ : ℕ) : ℝ) = (M k : ℝ) * minEnergyOn f n₀ (cube d L₀) +
        C * Sgrid * δ ^ (-s) * ((M k : ℝ) * (n₀ : ℝ) ^ 2) := by
      rw [Nat.cast_mul]; simp only [B]; field_simp [hn₀_rpos.ne']
    linarith
  have hdiv_step : minEnergyOn f (N k) (ℓ k • Ω) / (N k : ℝ) ≤
      ((N k : ℝ) / ((M k * n₀ : ℕ) : ℝ)) *
        (minEnergyOn f (M k * n₀) (ℓ k • Ω) / ((M k * n₀ : ℕ) : ℝ)) +
      2 * ((N k : ℝ) / ((M k * n₀ : ℕ) : ℝ) - 1) * f 0 := by
    rw [div_le_iff₀ hNpos]
    exact (minEnergyOn_duplication_ratio hf_nn hN'_pos hN'_le_N hΩ_ne.smul_set).trans_eq
      (by field_simp [(Nat.cast_pos.mpr hN'_pos : (0 : ℝ) < (M k * n₀ : ℕ)).ne'])
  exact (hdiv_step.trans (add_le_add (mul_le_mul_of_nonneg_left hpack_div (by positivity))
    le_rfl)).trans_lt hRHS

private lemma exists_shifted_complement_in_cube {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_fr : volume (frontier Ω) = 0) :
    ∃ (v₀ : EuclideanSpace ℝ (Fin d)) (B : ℝ), 0 < B ∧ closure (v₀ +ᵥ Ω) ⊆ cube d B ∧
      volume (frontier (cube d B \ closure (v₀ +ᵥ Ω))) = 0 ∧
      (volume (cube d B \ closure (v₀ +ᵥ Ω))).toReal = B ^ d - (volume Ω).toReal ∧
      0 < (volume (cube d B \ closure (v₀ +ᵥ Ω))).toReal := by
  classical
  obtain ⟨R, hRpos, hR⟩ := hΩ_bdd.subset_ball_lt 0 0
  let v₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ R + 1)
  let B : ℝ := 2 * R + 2; have hBpos : 0 < B := by positivity
  let Ω' : Set (EuclideanSpace ℝ (Fin d)) := v₀ +ᵥ Ω
  have hcoord_lt {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (i : Fin d) : |x i| < R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans_lt
      (by simpa [Metric.mem_ball, dist_zero_right] using hR hx)
  have hΩ'_sub : closure Ω' ⊆ cube d B := (isClosed_cube d B).closure_subset_iff.mpr <| by
    rintro _ ⟨x, hx, rfl⟩ i; have := abs_lt.mp (hcoord_lt hx i)
    exact ⟨by simp [vadd_eq_add, v₀]; linarith, by simp [vadd_eq_add, v₀, B]; linarith⟩
  have hΩ'_vol : volume Ω' = volume Ω := measure_vadd volume v₀ Ω
  have hΩ'_fr : volume (frontier Ω') = 0 := by
    rw [show frontier Ω' = v₀ +ᵥ frontier Ω from ((Homeomorph.addLeft v₀).image_frontier Ω).symm,
      measure_vadd, hΩ_fr]
  have hΩ'_cl_vol : volume (closure Ω') = volume Ω := by
    have _ : MeasurableSet Ω' := hΩ_meas.const_vadd v₀
    exact le_antisymm ((measure_mono (show closure Ω' ⊆ Ω' ∪ frontier Ω' from fun x hx ↦
      if h : x ∈ Ω' then Or.inl h else Or.inr ⟨hx, fun hi ↦ h (interior_subset hi)⟩)).trans
      ((measure_union_le _ _).trans_eq (by rw [hΩ'_vol, hΩ'_fr, add_zero])))
      (hΩ'_vol ▸ measure_mono subset_closure)
  let U : Set (EuclideanSpace ℝ (Fin d)) := cube d B \ closure Ω'
  refine ⟨v₀, B, hBpos, hΩ'_sub, ?_, ?_, ?_⟩
  · refine measure_mono_null ((frontier_inter_subset (cube d B) (closure Ω')ᶜ).trans
      (Set.union_subset (Set.inter_subset_left.trans Set.subset_union_left) fun _ hx ↦ ?_))
      (measure_union_null (Convex.addHaar_frontier volume (convex_cube d B)) hΩ'_fr)
    rw [Set.mem_inter_iff, frontier_compl] at hx
    exact Or.inr ⟨by simpa [closure_closure] using hx.2.1,
      fun hi ↦ hx.2.2 (interior_mono subset_closure hi)⟩
  · rw [measure_sdiff hΩ'_sub isClosed_closure.nullMeasurableSet
        (hΩ'_cl_vol.symm ▸ hΩ_bdd.measure_lt_top.ne),
      ENNReal.toReal_sub_of_le (measure_mono hΩ'_sub) (isBounded_cube d B).measure_lt_top.ne,
      volume_cube_toReal d hBpos.le, hΩ'_cl_vol]
  · have hsub1 : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} ⊆ U := fun x hx ↦
      ⟨fun i ↦ ⟨(hx i).1.le, by linarith [(hx i).2]⟩, fun hcl ↦ by
        have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin d) | ∀ i, 1 ≤ y i} := by
          rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ i, 1 ≤ y i} =
              ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Set.Ici 1 by ext; simp]
          exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)
        have hge := hclosed.closure_subset_iff.mpr (by
          rintro _ ⟨y, hy, rfl⟩ i; have := abs_lt.mp (hcoord_lt hy i)
          simp [vadd_eq_add, v₀]; linarith) hcl ⟨0, hd⟩
        linarith [(hx ⟨0, hd⟩).2]⟩
    have hvol1 : volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} = 1 := by
      rw [volume_box_eq _ fun _ ↦ measurableSet_Ioo]; simp [Real.volume_Ioo]
    simpa using lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono
      ((isBounded_cube d B).subset Set.sdiff_subset).measure_lt_top.ne (hvol1 ▸ measure_mono hsub1))

private lemma basicfisherlemma_lower {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    {ρ : ℝ} (hρ : 0 < ρ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_fr : volume (frontier Ω) = 0)
    (hΩ_pos : 0 < volume Ω) {N : ℕ → ℕ} {ℓ : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hdens : Tendsto (fun k ↦ (N k : ℝ) / (ℓ k ^ d * (volume Ω).toReal)) atTop (nhds ρ))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, fisherEnergyConstant d f ρ - η <
      minEnergyOn f (N k) (ℓ k • Ω) / (N k : ℝ) := by
  classical
  obtain ⟨hf_nn, s, hs, C, hC, R₀, hR₀, hdecay⟩ := hf
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hΩ_pos.ne' hΩ_bdd.measure_lt_top.ne
  have hΩ_ne : Ω.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hΩ_pos
  obtain ⟨v₀, B, hBpos, hΩ'_sub, hU_fr, hU_vol, hU_vol_pos⟩ :=
    exists_shifted_complement_in_cube hd hΩ_meas hΩ_bdd hΩ_fr
  let Ω' : Set (EuclideanSpace ℝ (Fin d)) := v₀ +ᵥ Ω
  let U : Set (EuclideanSpace ℝ (Fin d)) := cube d B \ closure Ω'
  have hU_bdd : Bornology.IsBounded U := (isBounded_cube d B).subset Set.sdiff_subset
  let CF := fisherEnergyConstant d f ρ; let Sgrid : ℝ := ∑' z : Fin d → ℤ, ‖z‖ ^ (-s)
  let h_eps : ℝ → ℝ := fun ε ↦ ((CF - ε) * (ρ * B ^ d) -
    ((volume U).toReal * ρ * (((1 + 3 * ε) ^ (2 * d)) / ((1 + 2 * ε) ^ d)) * (CF + ε) +
      (volume U).toReal * ρ * (2 * ((1 + 3 * ε) ^ d - 1) * (1 + 3 * ε) ^ d / (1 + 2 * ε) ^ d) *
        f 0)) / (ρ * (volume Ω).toReal)
  have hh0 : h_eps 0 = CF := by
    simp only [h_eps, U, Ω', mul_zero, add_zero, sub_zero, one_pow, div_one, sub_self, zero_mul,
      mul_one, hU_vol]; field_simp [hρ.ne', hvol_pos.ne']; ring
  obtain ⟨ε, hε_pos, hε_gt⟩ : ∃ ε > 0, CF - η < h_eps ε := exists_pos_of_eventually_nhds_zero <|
    (show ContinuousAt h_eps 0 by fun_prop (disch := positivity)).eventually
      (Ioi_mem_nhds (a := CF - η) (by rw [hh0]; linarith))
  have hbu := isBoundedUnder_cube_energy hd ⟨hf_nn, s, hs, C, hC, R₀, hR₀, hdecay⟩ hρ
  have hfreq : ∃ᶠ L in atTop, minEnergyOn f ⌊ρ * L ^ d⌋₊ (cube d L) / (ρ * L ^ d) < CF + ε :=
    frequently_lt_of_liminf_lt hbu.1.isCoboundedUnder_ge (lt_add_of_pos_right CF hε_pos)
  let c₃ : ℝ := (1 + 3 * ε) ^ d * ρ; have hc₃_pos : 0 < c₃ := by positivity
  let R_expr (L₀ : ℝ) : ℝ :=
    let nb := ⌊ρ * L₀ ^ d⌋₊; let n₀ := ⌈c₃ * L₀ ^ d⌉₊
    ((volume U).toReal / (L₀ * (1 + 2 * ε)) ^ d) *
      (((n₀ : ℝ) / (nb : ℝ)) ^ 2 * ((CF + ε) * (ρ * L₀ ^ d)) +
        2 * ((n₀ : ℝ) - (nb : ℝ)) * ((n₀ : ℝ) / (nb : ℝ)) * f 0) +
    (C * Sgrid * (ε * L₀) ^ (-s)) *
      (((volume U).toReal / (L₀ * (1 + 2 * ε)) ^ d) * (n₀ : ℝ) ^ 2 +
        2 * (ρ * (volume Ω).toReal) * (n₀ : ℝ))
  let R_lim : ℝ := (volume U).toReal * ρ * (((1 + 3 * ε) ^ (2 * d)) / ((1 + 2 * ε) ^ d)) *
    (CF + ε) + (volume U).toReal * ρ *
    (2 * ((1 + 3 * ε) ^ d - 1) * (1 + 3 * ε) ^ d / (1 + 2 * ε) ^ d) * f 0
  have hpow_at := Tendsto.const_mul_atTop hρ (tendsto_pow_atTop (Nat.ne_zero_of_lt hd))
  have hR_tendsto : Tendsto R_expr atTop (nhds R_lim) := by
    have hfl := tendsto_floor_div_self hd hρ; have hcl := tendsto_ceil_div_self hd hc₃_pos
    have hcl' : Tendsto (fun L₀ : ℝ ↦ (⌈c₃ * L₀ ^ d⌉₊ : ℝ) / (ρ * L₀ ^ d))
        atTop (nhds ((1 + 3 * ε) ^ d)) := by
      have h1 := hcl.const_mul ((1 + 3 * ε) ^ d); rw [mul_one] at h1
      refine h1.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL₀
      simp only [c₃]; field_simp [(pow_pos hL₀ d).ne', hρ.ne']
    have hrat : Tendsto (fun L₀ : ℝ ↦ (⌈c₃ * L₀ ^ d⌉₊ : ℝ) / (⌊ρ * L₀ ^ d⌋₊ : ℝ))
        atTop (nhds ((1 + 3 * ε) ^ d)) := by
      have h1 := hcl'.div hfl one_ne_zero; rw [div_one] at h1
      refine h1.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL₀
      dsimp only [Pi.div_apply]; field_simp [(mul_pos hρ (pow_pos hL₀ d)).ne']
    have hmain : Tendsto (fun L₀ : ℝ ↦ ((volume U).toReal / (L₀ * (1 + 2 * ε)) ^ d) *
        (((⌈c₃ * L₀ ^ d⌉₊ : ℝ) / (⌊ρ * L₀ ^ d⌋₊ : ℝ)) ^ 2 * ((CF + ε) * (ρ * L₀ ^ d)) +
          2 * ((⌈c₃ * L₀ ^ d⌉₊ : ℝ) - (⌊ρ * L₀ ^ d⌋₊ : ℝ)) *
            ((⌈c₃ * L₀ ^ d⌉₊ : ℝ) / (⌊ρ * L₀ ^ d⌋₊ : ℝ)) * f 0)) atTop (nhds R_lim) := by
      have h1 := (((hrat.pow 2).const_mul ((volume U).toReal * ρ / (1 + 2 * ε) ^ d)).mul_const
        (CF + ε)).add ((((hcl'.sub hfl).mul hrat).const_mul
          (2 * (volume U).toReal * ρ / (1 + 2 * ε) ^ d)).mul_const (f 0))
      rw [show (volume U).toReal * ρ / (1 + 2 * ε) ^ d * ((1 + 3 * ε) ^ d) ^ 2 * (CF + ε) +
        2 * (volume U).toReal * ρ / (1 + 2 * ε) ^ d * (((1 + 3 * ε) ^ d - 1) * (1 + 3 * ε) ^ d) *
          f 0 = R_lim by simp only [R_lim, ← pow_mul, mul_comm d 2]; ring] at h1
      refine h1.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL₀
      rw [mul_pow]; field_simp [(pow_pos hL₀ d).ne', hρ.ne']
    have htail : Tendsto (fun L₀ : ℝ ↦ (C * Sgrid * (ε * L₀) ^ (-s)) *
        (((volume U).toReal / (L₀ * (1 + 2 * ε)) ^ d) * (⌈c₃ * L₀ ^ d⌉₊ : ℝ) ^ 2 +
          2 * (ρ * (volume Ω).toReal) * (⌈c₃ * L₀ ^ d⌉₊ : ℝ))) atTop (nhds 0) := by
      have hrpow : Tendsto (fun L₀ : ℝ ↦ L₀ ^ ((d : ℝ) - s)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -((d : ℝ) - s))).congr fun _ ↦ by ring_nf
      have hcl'' : Tendsto (fun L₀ : ℝ ↦ (⌈c₃ * L₀ ^ d⌉₊ : ℝ) / L₀ ^ d) atTop (nhds c₃) := by
        have h1 : Tendsto (fun L₀ : ℝ ↦ c₃ * ((⌈c₃ * L₀ ^ d⌉₊ : ℝ) / (c₃ * L₀ ^ d)))
            atTop (nhds c₃) := by simpa using hcl.const_mul c₃
        exact h1.congr fun _ ↦ by field_simp [hc₃_pos.ne']
      have hprod := (hrpow.const_mul (C * Sgrid * ε ^ (-s))).mul
        (((hcl''.pow 2).const_mul ((volume U).toReal / (1 + 2 * ε) ^ d)).add
          (hcl''.const_mul (2 * (ρ * (volume Ω).toReal))))
      rw [mul_zero, zero_mul] at hprod
      refine hprod.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL₀
      rw [Real.mul_rpow hε_pos.le hL₀.le, sub_eq_add_neg, Real.rpow_add hL₀, Real.rpow_natCast,
        mul_pow]; field_simp [(pow_pos hL₀ d).ne']
    simpa [R_expr] using hmain.add htail
  have hR_target : R_lim < (CF - ε) * (ρ * B ^ d) - (CF - η) * (ρ * (volume Ω).toReal) := by
    have := (lt_div_iff₀ (mul_pos hρ hvol_pos)).mp hε_gt; linarith
  obtain ⟨L₀, hu_lt, hR_le, h2, hR_lt⟩ := (hfreq.and_eventually
    ((eventually_ge_atTop (R₀ / ε)).and ((hpow_at.eventually (eventually_ge_atTop (1 : ℝ))).and
      (hR_tendsto.eventually (Iio_mem_nhds hR_target))))).exists
  have hnb_pos : 1 ≤ ⌊ρ * L₀ ^ d⌋₊ := Nat.le_floor (by simpa using h2)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (div_pos hR₀ hε_pos) hR_le
  let δ : ℝ := ε * L₀; have hδ_ge : R₀ ≤ δ := by simpa [δ] using (div_le_iff₀' hε_pos).mp hR_le
  have hδ_pos : 0 < δ := hR₀.trans_le hδ_ge
  let P : ℝ := L₀ + 2 * δ; have hP_eq : P = L₀ * (1 + 2 * ε) := by simp [P, δ]; ring
  have hP_pos : 0 < P := by positivity
  let nb : ℕ := ⌊ρ * L₀ ^ d⌋₊; let n₀ : ℕ := ⌈c₃ * L₀ ^ d⌉₊
  have hnb_le_n₀ : nb ≤ n₀ := by
    have h1 : (1 : ℝ) ≤ (1 + 3 * ε) ^ d := one_le_pow₀ (by linarith)
    have h2 : ρ * L₀ ^ d ≤ c₃ * L₀ ^ d := by
      dsimp only [c₃]; nlinarith [mul_pos hρ (pow_pos hL₀_pos d)]
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ ρ * L₀ ^ d)).trans (h2.trans (Nat.le_ceil _))
  have hmin_n₀_le : minEnergyOn f n₀ (cube d L₀) ≤
      ((n₀ : ℝ) / (nb : ℝ)) ^ 2 * ((CF + ε) * (ρ * L₀ ^ d)) +
        2 * ((n₀ : ℝ) - (nb : ℝ)) * ((n₀ : ℝ) / (nb : ℝ)) * f 0 :=
    (minEnergyOn_duplication_ratio hf_nn hnb_pos hnb_le_n₀ ⟨0, zero_mem_cube d hL₀_pos.le⟩).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        ((div_lt_iff₀ (mul_pos hρ (pow_pos hL₀_pos d))).mp hu_lt).le
        (sq_nonneg ((n₀ : ℝ) / (nb : ℝ)))) le_rfl)
  let M : ℕ → ℕ := fun k ↦ Nat.card (cellSet d P (ℓ k • U))
  have hM_ratio : Tendsto (fun k ↦ (M k : ℝ) / ℓ k ^ d) atTop
      (nhds ((volume U).toReal / P ^ d)) :=
    (tendsto_card_cellSet_smul hd hP_pos hU_bdd hU_fr).comp hℓ
  have hN_ratio := tendsto_N_div_pow_of_dens hvol_pos hℓ hdens
  have htot_ratio : Tendsto (fun k ↦ ((N k + M k * n₀ : ℕ) : ℝ) / ℓ k ^ d) atTop
      (nhds (ρ * (volume Ω).toReal + (volume U).toReal / P ^ d * (n₀ : ℝ))) :=
    (hN_ratio.add (hM_ratio.mul_const (n₀ : ℝ))).congr fun _ ↦ by push_cast; ring
  have htot_gt : ρ * B ^ d < ρ * (volume Ω).toReal + (volume U).toReal / P ^ d * (n₀ : ℝ) := by
    have hrat_gt : (1 : ℝ) < ((1 + 3 * ε) / (1 + 2 * ε)) ^ d :=
      one_lt_pow₀ (by rw [one_lt_div (by positivity)]; linarith) (Nat.ne_zero_of_lt hd)
    have h2 : ρ * (volume U).toReal < (volume U).toReal / P ^ d * (n₀ : ℝ) := by
      rw [hP_eq, mul_pow]
      have h3 := mul_le_mul_of_nonneg_left (Nat.le_ceil (c₃ * L₀ ^ d))
        (by positivity : 0 ≤ (volume U).toReal / (L₀ ^ d * (1 + 2 * ε) ^ d))
      have h4 : (volume U).toReal / (L₀ ^ d * (1 + 2 * ε) ^ d) * (c₃ * L₀ ^ d) =
          ρ * (volume U).toReal * ((1 + 3 * ε) / (1 + 2 * ε)) ^ d := by
        simp only [c₃]; rw [div_pow]; field_simp [(pow_pos hL₀_pos d).ne']
      nlinarith [mul_pos hρ hU_vol_pos]
    rw [hU_vol] at h2 ⊢; linarith
  let E_rhs (k : ℕ) : ℝ := ((M k : ℝ) / ℓ k ^ d) *
      (((n₀ : ℝ) / (nb : ℝ)) ^ 2 * ((CF + ε) * (ρ * L₀ ^ d)) +
        2 * ((n₀ : ℝ) - (nb : ℝ)) * ((n₀ : ℝ) / (nb : ℝ)) * f 0) +
    (C * Sgrid * δ ^ (-s)) *
      (((M k : ℝ) / ℓ k ^ d) * (n₀ : ℝ) ^ 2 + 2 * ((N k : ℝ) / ℓ k ^ d) * (n₀ : ℝ))
  have hE_rhs_lim : Tendsto E_rhs atTop (nhds (R_expr L₀)) := by
    simpa only [E_rhs, R_expr, hP_eq, δ, nb, n₀] using (hM_ratio.mul_const _).add
      (((hM_ratio.mul_const ((n₀ : ℝ) ^ 2)).add
        ((hN_ratio.const_mul 2).mul_const (n₀ : ℝ))).const_mul (C * Sgrid * δ ^ (-s)))
  have hcomb_lim := ((tendsto_const_nhds (x := (CF - ε) * (ρ * B ^ d))).sub hE_rhs_lim).div
    hN_ratio (mul_pos hρ hvol_pos).ne'
  have hcomb_gt : CF - η < ((CF - ε) * (ρ * B ^ d) - R_expr L₀) / (ρ * (volume Ω).toReal) := by
    rw [lt_div_iff₀ (mul_pos hρ hvol_pos)]; linarith
  filter_upwards [hℓ.eventually (eventually_gt_atTop (0 : ℝ)),
    hN.eventually (eventually_ge_atTop 1), htot_ratio.eventually (Ioi_mem_nhds htot_gt),
    (Tendsto.atTop_mul_const hBpos hℓ).eventually
      (eventually_lt_of_lt_liminf (sub_lt_self CF hε_pos) hbu.2),
    hcomb_lim.eventually (Ioi_mem_nhds hcomb_gt)] with k hℓk hN1 htot_k hu_k hcomb_k
  have hNpos : (0 : ℝ) < N k := Nat.cast_pos.mpr hN1; have hℓd_pos : 0 < ℓ k ^ d := pow_pos hℓk d
  have hfloor_le : ⌊ρ * (ℓ k * B) ^ d⌋₊ ≤ N k + M k * n₀ := Nat.floor_le_of_le <| by
    have := (lt_div_iff₀ hℓd_pos).mp htot_k; rw [mul_pow]; linarith
  have hfin := cellSet_finite hP_pos (hU_bdd.smul₀ (ℓ k)); let I := hfin.toFinset
  have hI_card : I.card = M k := by
    simp only [M, I, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  have hsub_cube : ℓ k • cube d B = cube d (ℓ k * B) := cube_smul_eq d hℓk
  have hpack := minEnergyOn_le_add_of_paddedCubes hf_nn hs hC hR₀ hdecay
    hL₀_pos.le hδ_ge I (ℓ k • Ω') (cube d (ℓ k * B)) (N k) n₀
    (Or.inr ((hΩ_ne.vadd_set).smul_set))
    (hsub_cube ▸ Set.smul_set_mono (subset_closure.trans hΩ'_sub))
    (fun a ha ↦ (paddedCube_subset_pitchCell hδ_pos a).trans
      ((hfin.mem_toFinset.mp ha).trans (hsub_cube ▸ Set.smul_set_mono Set.sdiff_subset)))
    (fun a ha ↦ Set.disjoint_left.mpr fun x hxa ⟨w, hw, heq⟩ ↦ by
      obtain ⟨u, hu, rfl⟩ := hfin.mem_toFinset.mp ha hxa
      exact hu.2 (subset_closure ((smul_right_injective _ hℓk.ne' heq.symm) ▸ hw)))
  have htrans : minEnergyOn f (N k) (ℓ k • Ω') = minEnergyOn f (N k) (ℓ k • Ω) := by
    rw [show ℓ k • Ω' = (ℓ k • v₀) +ᵥ (ℓ k • Ω) by
      ext x; simp only [Ω', Set.mem_smul_set_iff_inv_smul_mem₀ hℓk.ne',
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      rw [show -v₀ + (ℓ k)⁻¹ • x = (ℓ k)⁻¹ • (-(ℓ k • v₀) + x) by
        rw [smul_add, smul_neg, inv_smul_smul₀ hℓk.ne']], minEnergyOn_translate]
  rw [hI_card, htrans] at hpack
  have h1 : (CF - ε) * (ρ * (ℓ k * B) ^ d) < minEnergyOn f (N k) (ℓ k • Ω) +
      (M k : ℝ) * (((n₀ : ℝ) / (nb : ℝ)) ^ 2 * ((CF + ε) * (ρ * L₀ ^ d)) +
        2 * ((n₀ : ℝ) - (nb : ℝ)) * ((n₀ : ℝ) / (nb : ℝ)) * f 0) +
      (C * Sgrid * δ ^ (-s)) * ((M k : ℝ) * (n₀ : ℝ) ^ 2 + 2 * (N k : ℝ) * (n₀ : ℝ)) := by
    have h0 := ((lt_div_iff₀ (mul_pos hρ (pow_pos (mul_pos hℓk hBpos) d))).mp hu_k).trans_le
      ((minEnergyOn_mono_points hf_nn hfloor_le _).trans hpack)
    have h2 := mul_le_mul_of_nonneg_left hmin_n₀_le (Nat.cast_nonneg (M k))
    linarith
  have hchain : (CF - ε) * (ρ * B ^ d) < minEnergyOn f (N k) (ℓ k • Ω) / ℓ k ^ d + E_rhs k :=
    lt_of_eq_of_lt (by rw [mul_pow]; field_simp [hℓd_pos.ne'])
      (lt_of_lt_of_le (div_lt_div_of_pos_right h1 hℓd_pos)
        (le_of_eq (by simp only [E_rhs]; field_simp [hℓd_pos.ne']; ring)))
  refine hcomb_k.trans (by
    dsimp only [Pi.div_apply]; rw [div_lt_iff₀ (div_pos hNpos hℓd_pos)]
    have : minEnergyOn f (N k) (ℓ k • Ω) / (N k : ℝ) * ((N k : ℝ) / ℓ k ^ d) =
        minEnergyOn f (N k) (ℓ k • Ω) / ℓ k ^ d := by field_simp [hNpos.ne']
    linarith)

/-- Fisher's thermodynamic limit: for `d ≥ 1`, any finite-valued `d`-rapid-decay potential `f`,
`ρ > 0`, bounded Jordan-measurable `Ω ⊆ ℝ^d` of positive volume, and sequences `N_k → ∞`,
`ℓ_k → ∞` with `N_k / (ℓ_k ^ d * Vol(Ω)) → ρ`, the minimal energy per particle
`minEnergyOn f (N k) (ℓ k • Ω) / N k` converges to `fisherEnergyConstant d f ρ`. -/
theorem basicfisherlemma {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    {ρ : ℝ} (hρ : 0 < ρ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_fr : volume (frontier Ω) = 0)
    (hΩ_pos : 0 < volume Ω) {N : ℕ → ℕ} {ℓ : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hdens : Tendsto (fun k ↦ (N k : ℝ) / (ℓ k ^ d * (volume Ω).toReal)) atTop (nhds ρ)) :
    Tendsto (fun k ↦ minEnergyOn f (N k) (ℓ k • Ω) / (N k : ℝ)) atTop
      (nhds (fisherEnergyConstant d f ρ)) := by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((basicfisherlemma_upper hd hf hρ hΩ_bdd hΩ_fr hΩ_pos hN hℓ hdens hη).and
      (basicfisherlemma_lower hd hf hρ hΩ_meas hΩ_bdd hΩ_fr hΩ_pos hN hℓ hdens hη))
  exact ⟨K, fun k hk ↦ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hK k hk).2], by linarith [(hK k hk).1]⟩⟩

/-- For any infinite configuration `C` of positive density `ρ` in `ℝ^d` (`d ≥ 1`) and any
`d`-rapid-decay potential `f`, `fisherEnergyConstant d f ρ ≤ lowerEnergy f C`. -/
theorem fisherEnergyConstant_le_lowerEnergy {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsRapidDecay d f) {ρ : ℝ} (hρ : 0 < ρ) {C : InfiniteConfig d} (hC : HasDensity C ρ) :
    (fisherEnergyConstant d f ρ : EReal) ≤ lowerEnergy f C := by
  rw [lowerEnergy_def, le_liminf_iff]; intro b hb
  obtain ⟨η, hη, hb_lt⟩ : ∃ η > 0, b < ((fisherEnergyConstant d f ρ - η : ℝ) : EReal) := by
    cases b using EReal.rec with
    | bot => exact ⟨1, one_pos, EReal.bot_lt_coe _⟩
    | top => exact absurd hb (not_lt.mpr le_top)
    | coe x =>
      have hx := EReal.coe_lt_coe_iff.mp hb
      exact ⟨(fisherEnergyConstant d f ρ - x) / 2, by linarith,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  suffices h : ∀ᶠ r : ℝ in atTop, fisherEnergyConstant d f ρ - η ≤
      multisetEnergy f (C.restrictBall r) / (C.cardInBall r : ℝ) by
    filter_upwards [h] with r hr; exact hb_lt.trans_le (EReal.coe_le_coe_iff.mpr hr)
  by_contra hnot
  have hfreq : ∃ᶠ r : ℝ in atTop, multisetEnergy f (C.restrictBall r) / (C.cardInBall r : ℝ) <
      fisherEnergyConstant d f ρ - η := by simpa [Filter.Frequently, not_le] using hnot
  choose r hr_ge hr_lt using fun k : ℕ ↦ Filter.frequently_atTop.mp hfreq ((k : ℝ) + 1)
  have hr_top : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hvol_ball_pos := volume_unitBall_toReal_pos hd
  let Nk : ℕ → ℕ := fun k ↦ C.cardInBall (r k)
  have hdens_k : Tendsto (fun k ↦ (Nk k : ℝ) /
      (r k ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal))
      atTop (nhds ρ) := (((hasDensity_iff C ρ).mp hC).comp hr_top).congr' (by
    filter_upwards [hr_top.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    change (C.cardInBall (r k) : ℝ) /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r k))).toReal = _
    rw [volume_ball_toReal_eq hd hk.le])
  have hNk_top : Tendsto Nk atTop atTop := tendsto_natCast_atTop_iff.mp <|
    (Tendsto.pos_mul_atTop hρ hdens_k (((tendsto_pow_atTop (Nat.ne_zero_of_lt hd)).comp
      hr_top).atTop_mul_const hvol_ball_pos)).congr' (by
      filter_upwards [hr_top.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
      dsimp only [Function.comp_apply]; field_simp [(mul_pos (pow_pos hk d) hvol_ball_pos).ne'])
  have hfish := basicfisherlemma hd hf hρ measurableSet_ball Metric.isBounded_ball
    (Convex.addHaar_frontier volume (convex_ball 0 1))
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one))
    hNk_top hr_top hdens_k
  obtain ⟨k, hgt, hrk_pos⟩ := ((hfish.eventually (Ioi_mem_nhds (sub_lt_self _ hη))).and
    (hr_top.eventually (eventually_gt_atTop (0 : ℝ)))).exists
  rw [show r k • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r k) by
    ext x; simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hrk_pos.ne', Metric.mem_ball,
      dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk_pos.le),
      inv_mul_lt_iff₀ hrk_pos, mul_one]] at hgt
  have := div_le_div_of_nonneg_right (minEnergyOn_le_multisetEnergy_restrictBall hf.1 C (r k))
    (Nat.cast_nonneg (Nk k))
  linarith [hr_lt k]

end FisherLimit

/-! ### 2. Hard-Core `[0, ∞]` Counterexample at Density `1` -/

section HardCoreCounterexample

/-- The `[0, ∞]`-valued hard-core radial potential: `⊤` for `r < 1` and `0` for `r ≥ 1`. -/
def hardCorePotential (r : ℝ) : ℝ≥0∞ := by classical exact if r < 1 then ⊤ else 0

/-- Definitional unfolding of `hardCorePotential`. -/
theorem hardCorePotential_def (r : ℝ) :
    hardCorePotential r = by classical exact if r < 1 then ⊤ else 0 := rfl

/-- `hardCorePotential` is lower semi-continuous on `ℝ`. -/
theorem lowerSemicontinuous_hardCorePotential : LowerSemicontinuous hardCorePotential := by
  classical
  intro x y hy
  refine (show IsOpen {r : ℝ | y < hardCorePotential r} by
    by_cases hy_top : y = ⊤
    · subst hy_top; simp [isOpen_empty]
    · rw [show {r : ℝ | y < hardCorePotential r} = Set.Iio 1 by
        ext r; simp only [Set.mem_ofPred_eq, hardCorePotential_def, Set.mem_Iio]
        split_ifs with hr <;> simp [lt_top_iff_ne_top.mpr hy_top, hr]]
      exact isOpen_Iio).mem_nhds hy

/-- `hardCorePotential` vanishes for all `r ≥ 1` (in particular, it has `1`-rapid decay). -/
theorem hardCorePotential_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    hardCorePotential (r ^ 2) = 0 := by
  classical simp [hardCorePotential_def, not_lt.mpr (by nlinarith : 1 ≤ r ^ 2)]

/-- Pairwise `[0, ∞]`-valued `f`-energy of a finite configuration `ω : Fin n → ℝ^d`. -/
def ennrealConfigEnergy {d n : ℕ} (f : ℝ → ℝ≥0∞)
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f (‖ω i - ω j‖ ^ 2)

/-- Minimal `[0, ∞]`-valued `N`-point `f`-energy on a set `X ⊆ ℝ^d`. -/
def ennrealMinEnergyOn {d : ℕ} (f : ℝ → ℝ≥0∞) (N : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  sInf {E | ∃ ω : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ω i ∈ X) ∧ E = ennrealConfigEnergy f ω}

/-- Along `N k = k + 3` and `ℓ k = k + 3` on `[0, 1] ⊆ ℝ¹`, placing points at `0, 1, ..., k + 2`
gives zero minimal hard-core energy. -/
theorem ennrealMinEnergyOn_hardCore_eq_zero (k : ℕ) :
    ennrealMinEnergyOn hardCorePotential (k + 3) (((k : ℝ) + 3) • cube 1 1) = 0 := by
  classical
  let ω : Fin (k + 3) → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ ↦ (i : ℝ))
  have hmem : ∀ i, ω i ∈ ((k : ℝ) + 3) • cube 1 1 := fun i ↦ by
    rw [cube_smul_eq 1 (by positivity : (0 : ℝ) < (k : ℝ) + 3), mul_one]
    exact fun _ ↦ ⟨Nat.cast_nonneg _, by dsimp [ω]; norm_cast; omega⟩
  have henergy : ennrealConfigEnergy hardCorePotential ω = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      have h1 : |((i : ℝ) - (j : ℝ))| ≤ ‖ω i - ω j‖ := by
        simpa [ω, Real.norm_eq_abs] using PiLp.norm_apply_le (ω i - ω j) 0
      have h2 : (1 : ℤ) ≤ |(i.val : ℤ) - (j.val : ℤ)| := Int.one_le_abs
        (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1.symm (Fin.ext (by omega)))
      exact hardCorePotential_eq_zero_of_one_le ((by exact_mod_cast h2 : (1 : ℝ) ≤ _).trans h1)
  exact le_antisymm ((sInf_le (s := {E | ∃ ω' : Fin (k + 3) → EuclideanSpace ℝ (Fin 1),
    (∀ i, ω' i ∈ ((k : ℝ) + 3) • cube 1 1) ∧ E = ennrealConfigEnergy hardCorePotential ω'})
    ⟨ω, hmem, rfl⟩).trans_eq henergy) bot_le

/-- Along `N k = k + 3` and `ℓ k = k + 1` on `[0, 1] ⊆ ℝ¹`, any `k + 3` points in `[0, k + 1]`
contain a pair at distance `< 1`, so the minimal hard-core energy is `⊤`. -/
theorem ennrealMinEnergyOn_hardCore_eq_top (k : ℕ) :
    ennrealMinEnergyOn hardCorePotential (k + 3) (((k : ℝ) + 1) • cube 1 1) = ⊤ := by
  classical
  refine eq_top_iff.mpr (le_sInf ?_); rintro _ ⟨ω, hω, rfl⟩
  rw [cube_smul_eq 1 (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_one] at hω
  let x : Fin (k + 3) → ℝ := fun i ↦ ω i 0
  let σ : Equiv.Perm (Fin (k + 3)) := Tuple.sort x; let y : Fin (k + 3) → ℝ := x ∘ σ
  obtain ⟨m, hm⟩ : ∃ m : Fin (k + 2), y m.succ - y m.castSucc < 1 := by
    by_contra! hge
    have hsum_ge : ((k + 2 : ℕ) : ℝ) ≤ ∑ m : Fin (k + 2), (y m.succ - y m.castSucc) := by
      simpa using Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hge m
    have htele : ∀ n : ℕ, ∀ z : Fin (n + 1) → ℝ,
        ∑ m : Fin n, (z m.succ - z m.castSucc) = z (Fin.last n) - z 0 := fun n z ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
        rw [ih (fun m ↦ z m.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring
    have := htele (k + 2) y; have : y (Fin.last (k + 2)) ≤ (k : ℝ) + 1 := (hω (σ _) 0).2
    have : 0 ≤ y 0 := (hω (σ 0) 0).1; push_cast at hsum_ge; linarith
  have hm_nn : 0 ≤ y m.succ - y m.castSucc :=
    sub_nonneg.mpr (Tuple.monotone_sort x (le_of_lt Fin.castSucc_lt_succ))
  have hij : σ m.castSucc ∈ Finset.univ.erase (σ m.succ) := Finset.mem_erase.mpr
    ⟨fun h ↦ Fin.castSucc_lt_succ.ne (σ.injective h), Finset.mem_univ _⟩
  have hterm : hardCorePotential (‖ω (σ m.succ) - ω (σ m.castSucc)‖ ^ 2) = ⊤ := by
    have hlt : ‖ω (σ m.succ) - ω (σ m.castSucc)‖ ^ 2 < 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      change (y m.succ - y m.castSucc) ^ 2 < 1; nlinarith
    simp [hardCorePotential_def, hlt]
  rw [← hterm]
  exact (Finset.single_le_sum (fun _ _ ↦ bot_le) hij).trans
    (Finset.single_le_sum (f := fun i' ↦ ∑ j' ∈ Finset.univ.erase i',
      hardCorePotential (‖ω i' - ω j'‖ ^ 2)) (fun _ _ ↦ bot_le) (Finset.mem_univ (σ m.succ)))

/-- Counterexample to the unrestricted `[0, ∞]`-valued Fisher limit: the lower semi-continuous
`1`-rapid-decay potential `hardCorePotential` on the unit interval `cube 1 1 ⊆ ℝ¹` at density
`ρ = 1` admits two admissible sequences `(N k, ℓ k)` along which the minimal energy per particle
converges to `0` and `⊤`, respectively. -/
theorem not_tendsto_fisher_hardCore :
    ¬ ∃ C : ℝ≥0∞, ∀ (N : ℕ → ℕ) (ℓ : ℕ → ℝ),
      Tendsto N atTop atTop → Tendsto ℓ atTop atTop →
      Tendsto (fun k ↦ (N k : ℝ) / (ℓ k ^ 1 * (volume (cube 1 1)).toReal)) atTop (nhds 1) →
      Tendsto (fun k ↦ ennrealMinEnergyOn hardCorePotential (N k) (ℓ k • cube 1 1) / (N k : ℝ≥0∞))
        atTop (nhds C) := by
  rintro ⟨C, hC⟩
  have hvol : (volume (cube 1 1)).toReal = 1 := by simp [volume_cube_toReal 1 zero_le_one]
  have hN : Tendsto (fun k : ℕ ↦ k + 3) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 3) tendsto_id
  have hℓ (c : ℝ) : Tendsto (fun k : ℕ ↦ (k : ℝ) + c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hd₁ : Tendsto (fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ) /
      (((k : ℝ) + 3) ^ 1 * (volume (cube 1 1)).toReal)) atTop (nhds 1) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [hvol, pow_one, mul_one]; push_cast; exact (div_self (by positivity)).symm
  have hd₂ : Tendsto (fun k : ℕ ↦ ((k + 3 : ℕ) : ℝ) /
      (((k : ℝ) + 1) ^ 1 * (volume (cube 1 1)).toReal)) atTop (nhds 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 + 2 / ((k : ℝ) + 1)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (hℓ 1))
    rw [add_zero] at h1
    exact h1.congr fun k ↦ by rw [hvol, pow_one, mul_one]; push_cast; field_simp; ring
  have h0 : Tendsto (fun k : ℕ ↦ ennrealMinEnergyOn hardCorePotential (k + 3)
      (((k : ℝ) + 3) • cube 1 1) / ((k + 3 : ℕ) : ℝ≥0∞)) atTop (nhds 0) := by
    simp [ennrealMinEnergyOn_hardCore_eq_zero]
  have htop : Tendsto (fun k : ℕ ↦ ennrealMinEnergyOn hardCorePotential (k + 3)
      (((k : ℝ) + 1) • cube 1 1) / ((k + 3 : ℕ) : ℝ≥0∞)) atTop (nhds ⊤) := by
    simp_rw [ennrealMinEnergyOn_hardCore_eq_top,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]
    exact tendsto_const_nhds
  exact ENNReal.zero_ne_top ((tendsto_nhds_unique (hC _ _ hN (hℓ 3) hd₁) h0).symm.trans
    (tendsto_nhds_unique (hC _ _ hN (hℓ 1) hd₂) htop))

end HardCoreCounterexample

/-! ### 3. Equivalence of Lattice Optimality Notions -/

section DefnEquivalences

private lemma tsum_rpow_ne_zero_le {d : ℕ} {Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} {s A : ℝ}
    (hA : 0 ≤ A) (hsumΦ : Summable fun u : Φ ↦ ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ (-s))
    {g : {u : Φ // (u : EuclideanSpace ℝ (Fin d)) ≠ 0} → ℝ} (hg_nn : ∀ u, 0 ≤ g u)
    (hg_le : ∀ u, g u ≤ A * ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ (-s)) :
    (∑' u, g u) ≤ A * ∑' u : Φ, ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ (-s) := by
  have hsum_r : Summable fun u : {u : Φ // (u : EuclideanSpace ℝ (Fin d)) ≠ 0} ↦
      A * ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ (-s) :=
    (hsumΦ.comp_injective Subtype.coe_injective).mul_left A
  refine ((Summable.of_nonneg_of_le hg_nn hg_le hsum_r).tsum_le_tsum hg_le hsum_r).trans
    (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left
      ((hsumΦ.comp_injective Subtype.coe_injective).tsum_le_tsum_of_inj Subtype.val
        Subtype.coe_injective (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl)
        hsumΦ) hA))

private lemma dist_shrunk_fundamentalDomain_ge {d : ℕ}
    (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Φ] [IsZLattice ℝ Φ] :
    ∃ c_sep > 0, ∀ (m : ℕ), 0 < m → ∀ {α : ℝ}, 0 < α → α < 1 →
      ∀ x ∈ ((m : ℝ) * (1 - α)) • closure (ZSpan.fundamentalDomain
          ((Module.Free.chooseBasis ℤ Φ).ofZLatticeBasis ℝ Φ)),
      ∀ y ∈ ((m : ℝ) * (1 - α)) • closure (ZSpan.fundamentalDomain
          ((Module.Free.chooseBasis ℤ Φ).ofZLatticeBasis ℝ Φ)),
      ∀ v ∈ (m : ℝ) • Φ, c_sep * α * ‖v‖ ≤ ‖x - y + v‖ := by
  let b := Module.Free.chooseBasis ℤ Φ; let b' := b.ofZLatticeBasis ℝ Φ; let e := b'.equivFunL
  let M₁ : ℝ := max ‖e.toContinuousLinearMap‖ 1; let M₂ : ℝ := max ‖e.symm.toContinuousLinearMap‖ 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(M₁ * M₂)⁻¹, by positivity, fun m hm α hα hα1 x hx y hy v hv ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  have hcoord (z : EuclideanSpace ℝ (Fin d))
      (hz : z ∈ closure (ZSpan.fundamentalDomain b')) (i : Module.Free.ChooseBasisIndex ℤ Φ) :
      e z i ∈ Set.Icc (0 : ℝ) 1 :=
    (isClosed_Icc.preimage ((continuous_apply i).comp e.continuous)).closure_subset_iff.mpr
      (fun t ht ↦ let h := (ZSpan.mem_fundamentalDomain b').mp ht i; ⟨h.1, h.2.le⟩) hz
  have hnorm_ew : α * ‖e w‖ ≤ ‖e (((1 - α) • x₀ - (1 - α) • y₀) + w)‖ := by
    rw [show α * ‖e w‖ ≤ ‖e (((1 - α) • x₀ - (1 - α) • y₀) + w)‖ ↔
        ‖e w‖ ≤ ‖e (((1 - α) • x₀ - (1 - α) • y₀) + w)‖ / α from
      ⟨(le_div_iff₀' hα).mpr, (le_div_iff₀' hα).mp⟩,
      pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hα.le)]
    intro i; rw [le_div_iff₀' hα]; refine le_trans ?_ (norm_le_pi_norm _ i)
    let k : ℤ := b.repr ⟨w, hw⟩ i
    have hk' : e w i = (k : ℝ) := by
      simpa [e, b', k] using b.ofZLatticeBasis_repr_apply (K := ℝ) (L := Φ) ⟨w, hw⟩ i
    have hx' := hcoord x₀ hx₀ i; have hy' := hcoord y₀ hy₀ i
    have hlin : e (((1 - α) • x₀ - (1 - α) • y₀) + w) i =
        (1 - α) * (e x₀ i - e y₀ i) + (k : ℝ) := by
      rw [map_add, map_sub, map_smul, map_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hk']; ring
    rw [hlin, hk', Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero, abs_zero, mul_zero]; exact abs_nonneg _
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hxy : |(1 - α) * (e x₀ i - e y₀ i)| ≤ 1 - α := by
        have h1 : |e x₀ i - e y₀ i| ≤ (1 : ℝ) :=
          abs_le.mpr ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩
        rw [abs_mul, abs_of_pos (sub_pos.mpr hα1)]; nlinarith
      have htri := abs_sub_abs_le_abs_sub (k : ℝ) (-((1 - α) * (e x₀ i - e y₀ i)))
      rw [sub_neg_eq_add, abs_neg, add_comm] at htri; nlinarith
  have h1 : ‖w‖ ≤ M₂ * ‖e w‖ := by
    have hsym := e.symm.toContinuousLinearMap.le_opNorm (e w)
    rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at hsym
    exact hsym.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : ‖e (((1 - α) • x₀ - (1 - α) • y₀) + w)‖ ≤
      M₁ * ‖((1 - α) • x₀ - (1 - α) • y₀) + w‖ :=
    (e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h3 : (M₁ * M₂)⁻¹ * α * ‖w‖ ≤ ‖((1 - α) • x₀ - (1 - α) • y₀) + w‖ := by
    rw [mul_assoc, inv_mul_le_iff₀ (mul_pos hM₁ hM₂)]
    calc α * ‖w‖ ≤ M₂ * (α * ‖e w‖) := by nlinarith [h1, hα]
      _ ≤ M₂ * ‖e (((1 - α) • x₀ - (1 - α) • y₀) + w)‖ := mul_le_mul_of_nonneg_left hnorm_ew hM₂.le
      _ ≤ (M₁ * M₂) * ‖((1 - α) • x₀ - (1 - α) • y₀) + w‖ := by nlinarith [h2, hM₂]
  rw [show ((m : ℝ) * (1 - α)) • x₀ - ((m : ℝ) * (1 - α)) • y₀ + (m : ℝ) • w =
      (m : ℝ) • (((1 - α) • x₀ - (1 - α) • y₀) + w) by rw [smul_add, smul_sub, mul_smul, mul_smul],
    norm_smul, norm_smul, Real.norm_of_nonneg hm_pos.le]
  linarith [mul_le_mul_of_nonneg_left h3 hm_pos.le]

private lemma periodize_smul_tail_bounds {d κ : ℕ}
    (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Φ] [IsZLattice ℝ Φ]
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℝ → ℝ} {s C R₀ : ℝ} (hf_nn : ∀ r ≥ 0, 0 ≤ f r) (hs : (d : ℝ) < s)
    (hC : 0 < C) (hR₀ : 0 < R₀) (hdecay : ∀ r ≥ R₀, f (r ^ 2) ≤ C * r ^ (-s))
    {c_sep δΦ : ℝ} (hc_sep : 0 < c_sep) (hδΦ_pos : 0 < δΦ)
    (hΦ_min : ∀ u : Φ, (u : EuclideanSpace ℝ (Fin d)) ≠ 0 → δΦ ≤ ‖(u : EuclideanSpace ℝ (Fin d))‖)
    (hsep : ∀ (m : ℕ), 0 < m → ∀ {α : ℝ}, 0 < α → α < 1 →
      ∀ x ∈ ((m : ℝ) * (1 - α)) • D, ∀ y ∈ ((m : ℝ) * (1 - α)) • D,
      ∀ v ∈ (m : ℝ) • Φ, c_sep * α * ‖v‖ ≤ ‖x - y + v‖)
    {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hm_big : R₀ / δΦ ≤ (m : ℝ)) (hmα_big : R₀ / (c_sep * δΦ) ≤ (m : ℝ) * α)
    (θ : Fin κ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ i, θ i ∈ ((m : ℝ) * (1 - α)) • D) :
    let SΦ := ∑' u : Φ, ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ (-s)
    periodicEnergy (periodizePotential f ((m : ℝ) • Φ)) θ ≤
      configEnergy f θ + (κ : ℝ) ^ 2 * (C * (c_sep * (m : ℝ) * α) ^ (-s) * SΦ) ∧
    (∑' v : {v : ↥((m : ℝ) • Φ) // (v : EuclideanSpace ℝ (Fin d)) ≠ 0},
      f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) ≤ C * SΦ * (m : ℝ) ^ (-s) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsumΦ : Summable fun u : Φ ↦ ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ (-s) :=
    ZLattice.summable_norm_rpow Φ (-s)
      (by rw [ZLattice.rank ℝ Φ, finrank_euclideanSpace_fin]; linarith)
  let SΦ : ℝ := ∑' u : Φ, ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ (-s)
  have hSΦ_nn : 0 ≤ SΦ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hfm : IsRapidDecay d (fun r ↦ f ((m : ℝ) ^ 2 * r)) :=
    ⟨fun r hr ↦ hf_nn _ (by positivity), s, hs, C * (m : ℝ) ^ (-s), by positivity,
      R₀ / (m : ℝ), by positivity, fun r hr ↦ by
        have hmr : R₀ ≤ (m : ℝ) * r := by rw [mul_comm]; exact (div_le_iff₀ hm_pos).mp hr
        dsimp only; rw [show (m : ℝ) ^ 2 * r ^ 2 = ((m : ℝ) * r) ^ 2 by ring]
        exact (hdecay _ hmr).trans_eq
          (by rw [Real.mul_rpow hm_pos.le ((div_pos hR₀ hm_pos).le.trans hr), mul_assoc])⟩
  have hsum_smul (x : EuclideanSpace ℝ (Fin d)) : periodizePotential f ((m : ℝ) • Φ) x =
      f (‖x‖ ^ 2) + ∑' u : {u : Φ // (u : EuclideanSpace ℝ (Fin d)) ≠ 0},
        f (‖x + (m : ℝ) • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
    rw [periodizePotential_def, ← (smulLatticeEquiv hm_pos.ne' Φ).tsum_eq]
    have hsum_e : Summable fun u : Φ ↦
        f (‖x + (m : ℝ) • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) :=
      (summable_periodizePotential_of_isRapidDecay hfm Φ ((m : ℝ)⁻¹ • x)).congr fun u ↦ by
        congr 1; rw [show x + (m : ℝ) • (u : EuclideanSpace ℝ (Fin d)) =
          (m : ℝ) • ((m : ℝ)⁻¹ • x + (u : EuclideanSpace ℝ (Fin d))) by
            rw [smul_add, smul_inv_smul₀ hm_pos.ne'], norm_smul, Real.norm_of_nonneg hm_pos.le,
          mul_pow]
    change (∑' u : Φ, f (‖x + (m : ℝ) • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2)) = _
    have hsub : (∑' u : {u : Φ // (u : EuclideanSpace ℝ (Fin d)) ≠ 0},
        f (‖x + (m : ℝ) • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2)) = _ :=
      tsum_subtype ({u : Φ | (u : EuclideanSpace ℝ (Fin d)) ≠ 0})
        (fun u : Φ ↦ f (‖x + (m : ℝ) • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2))
    rw [hsum_e.tsum_eq_add_tsum_ite (0 : Φ), ZeroMemClass.coe_zero, smul_zero, add_zero, hsub]
    congr 1; refine tsum_congr fun u ↦ ?_; by_cases hu : u = 0
    · subst hu; simp
    · simp only [hu, ↓reduceIte]; symm
      exact Set.indicator_of_mem (show u ∈ {u : Φ | (u : EuclideanSpace ℝ (Fin d)) ≠ 0}
        from fun h ↦ hu (Subtype.ext h)) _
  dsimp only
  constructor
  · rw [periodicEnergy_def, configEnergy_def]; simp_rw [hsum_smul, Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    have hterm (i j : Fin κ) : (∑' u : {u : Φ // (u : EuclideanSpace ℝ (Fin d)) ≠ 0},
        f (‖θ i - θ j + (m : ℝ) • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2)) ≤
        C * (c_sep * (m : ℝ) * α) ^ (-s) * SΦ :=
      tsum_rpow_ne_zero_le (A := C * (c_sep * (m : ℝ) * α) ^ (-s)) (by positivity) hsumΦ
        (fun _ ↦ hf_nn _ (sq_nonneg _)) fun u ↦ by
          have hdist := hsep m hm hα hα1 (θ i) (hθ i) (θ j) (hθ j) _
            (Submodule.smul_mem_pointwise_smul _ _ _ u.1.2)
          rw [norm_smul, Real.norm_of_nonneg hm_pos.le] at hdist
          have hR_le : R₀ ≤ c_sep * (m : ℝ) * α * ‖(u : EuclideanSpace ℝ (Fin d))‖ := by
            have h1 : R₀ ≤ c_sep * δΦ * ((m : ℝ) * α) := by
              have := (div_le_iff₀ (mul_pos hc_sep hδΦ_pos)).mp hmα_big; linarith
            exact (h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hΦ_min u.1 u.2) hc_sep.le)
              (mul_pos hm_pos hα).le)).trans_eq (by ring)
          have hdist' : c_sep * (m : ℝ) * α * ‖(u : EuclideanSpace ℝ (Fin d))‖ ≤
              ‖θ i - θ j + (m : ℝ) • (u : EuclideanSpace ℝ (Fin d))‖ := by linarith
          exact (hdecay _ (hR_le.trans hdist')).trans ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (hR₀.trans_le hR_le) hdist' (by linarith)) hC.le).trans_eq
            (by rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← mul_assoc]))
    exact (Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ hterm i j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
        positivity)).trans_eq (by simp [SΦ, sq, mul_assoc])
  · let e_nz : {u : Φ // (u : EuclideanSpace ℝ (Fin d)) ≠ 0} ≃
        {v : ↥((m : ℝ) • Φ) // (v : EuclideanSpace ℝ (Fin d)) ≠ 0} :=
      (smulLatticeEquiv hm_pos.ne' Φ).subtypeEquiv fun _ ↦ by simp [hm_pos.ne']
    rw [← e_nz.tsum_eq]
    refine (tsum_rpow_ne_zero_le (A := C * (m : ℝ) ^ (-s)) (by positivity) hsumΦ
      (fun _ ↦ hf_nn _ (sq_nonneg _)) fun u ↦ ?_).trans_eq (by ring)
    change f (‖(m : ℝ) • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) ≤ _
    rw [norm_smul, Real.norm_of_nonneg hm_pos.le]
    have hR : R₀ ≤ (m : ℝ) * ‖(u : EuclideanSpace ℝ (Fin d))‖ :=
      ((div_le_iff₀ hδΦ_pos).mp hm_big).trans (mul_le_mul_of_nonneg_left (hΦ_min u.1 u.2) hm_pos.le)
    exact (hdecay _ hR).trans_eq (by rw [Real.mul_rpow hm_pos.le (norm_nonneg _), ← mul_assoc])

private lemma isInfiniteOptimal_of_infinite_scalings {d : ℕ} (hd : 1 ≤ d)
    (Λ Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] [DiscreteTopology Φ] [IsZLattice ℝ Φ]
    (hΦΛ : Φ ≤ Λ) {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    (hS_inf : {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin d)),
      IsCosetReps ((m : ℝ) • Φ) Λ ω →
        IsOptimalConfig (periodizePotential f ((m : ℝ) • Φ)) ω}.Infinite) :
    IsInfiniteOptimal f (ZLattice.covolume Λ volume)⁻¹ (latticeConfig Λ) := by
  classical
  obtain ⟨hf_nn, s, hs, C, hC, R₀, hR₀, hdecay⟩ := hf
  let hf' : IsRapidDecay d f := ⟨hf_nn, s, hs, C, hC, R₀, hR₀, hdecay⟩
  let ρ : ℝ := (ZLattice.covolume Λ volume)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (ZLattice.covolume_pos Λ volume)
  refine ⟨_, latticeConfig_hasDensity hd Λ, latticeConfig_hasAverageEnergy hd Λ hf',
    fun _ hC_dens ↦ (EReal.coe_le_coe_iff.mpr ?_).trans
      (fisherEnergyConstant_le_lowerEnergy hd hf' hρ_pos hC_dens)⟩
  let S : Set ℕ := {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin d)),
    IsCosetReps ((m : ℝ) • Φ) Λ ω → IsOptimalConfig (periodizePotential f ((m : ℝ) • Φ)) ω}
  let m := Nat.nth (· ∈ S); have hm_mem (k : ℕ) : m k ∈ S := Nat.nth_mem_of_infinite hS_inf k
  have hm_pos (k : ℕ) : 0 < m k := (hm_mem k).1
  have hm_top : Tendsto m atTop atTop := (Nat.nth_strictMono hS_inf).tendsto_atTop
  have hm_rtop : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm_top
  let b := Module.Free.chooseBasis ℤ Φ; let b' := b.ofZLatticeBasis ℝ Φ
  let D : Set (EuclideanSpace ℝ (Fin d)) := closure (ZSpan.fundamentalDomain b')
  have hfd_conv : Convex ℝ (ZSpan.fundamentalDomain b') := fun x hx y hy a b ha hb hab ↦
    (ZSpan.mem_fundamentalDomain b').mpr fun i ↦ by
      rw [map_add, map_smul, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact convex_Ico 0 1 ((ZSpan.mem_fundamentalDomain b').mp hx i)
        ((ZSpan.mem_fundamentalDomain b').mp hy i) ha hb hab
  have hD_vol : (volume D).toReal = ZLattice.covolume Φ volume := by
    have hcl : volume D = volume (ZSpan.fundamentalDomain b') := le_antisymm
      ((measure_mono (show D ⊆ ZSpan.fundamentalDomain b' ∪ frontier (ZSpan.fundamentalDomain b')
        from fun x hx ↦ if h : x ∈ ZSpan.fundamentalDomain b' then Or.inl h else
          Or.inr ⟨hx, fun hi ↦ h (interior_subset hi)⟩)).trans ((measure_union_le _ _).trans_eq
        (by rw [Convex.addHaar_frontier volume hfd_conv, add_zero]))) (measure_mono subset_closure)
    rw [hcl, ZLattice.covolume_eq_measure_fundamentalDomain Φ volume
      (ZLattice.isAddFundamentalDomain b volume), measureReal_def]
  have hD_vol_pos : 0 < volume D :=
    (ENNReal.toReal_pos_iff.mp (hD_vol ▸ ZLattice.covolume_pos Φ volume)).1
  have hD_ne : D.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hD_vol_pos
  obtain ⟨κ₀, ω₀, hω₀⟩ := exists_isCosetReps_of_le hΦΛ
  obtain ⟨hκ₀_pos, hκ₀_eq⟩ := card_eq_covolume_div_of_isCosetReps hΦΛ hω₀
  let ε := s - (d : ℝ); have hε_pos : 0 < ε := sub_pos.mpr hs; have hs_pos : 0 < s := by linarith
  let α : ℕ → ℝ := fun k ↦ (2 * (m k : ℝ) ^ (ε / (2 * s)))⁻¹
  have hα_pos (k : ℕ) : 0 < α k := by
    have : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm_pos k); positivity
  have hα_le_half (k : ℕ) : α k ≤ 1 / 2 := by
    have hpow : (1 : ℝ) ≤ (m k : ℝ) ^ (ε / (2 * s)) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (hm_pos k)) (by positivity)
    rw [one_div]; exact inv_anti₀ two_pos (by linarith)
  have hα_zero : Tendsto α atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (Tendsto.const_mul_atTop two_pos ((tendsto_rpow_atTop (by positivity)).comp hm_rtop))
  let κk : ℕ → ℕ := fun k ↦ κ₀ * (m k) ^ d; let ℓk : ℕ → ℝ := fun k ↦ (m k : ℝ) * (1 - α k)
  have hκk_top : Tendsto κk atTop atTop := tendsto_atTop_mono
    (fun k ↦ Nat.le_mul_of_pos_left _ hκ₀_pos)
    ((tendsto_pow_atTop (Nat.ne_zero_of_lt hd)).comp hm_top)
  have hℓk_top : Tendsto ℓk atTop atTop := tendsto_atTop_mono
    (fun k ↦ by nlinarith [hα_le_half k, Nat.cast_nonneg (α := ℝ) (m k)])
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hm_rtop)
  have hdens_k : Tendsto (fun k ↦ (κk k : ℝ) / (ℓk k ^ d * (volume D).toReal))
      atTop (nhds ρ) := by
    have h1 : Tendsto (fun k ↦ ρ / (1 - α k) ^ d) atTop (nhds (ρ / (1 - 0) ^ d)) :=
      (tendsto_const_nhds (x := ρ)).div (((tendsto_const_nhds (x := (1 : ℝ))).sub hα_zero).pow d)
        (by norm_num)
    rw [sub_zero, one_pow, div_one] at h1
    refine h1.congr fun k ↦ ?_
    have hmk : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm_pos k)
    simp only [κk, ℓk, Nat.cast_mul, Nat.cast_pow, mul_pow, hD_vol, hκ₀_eq, ρ]
    field_simp [(ZLattice.covolume_pos Φ volume).ne', (pow_pos hmk d).ne']
  have hfish := basicfisherlemma hd hf' hρ_pos isClosed_closure.measurableSet
    (ZSpan.fundamentalDomain_isBounded b').closure
    (Convex.addHaar_frontier volume hfd_conv.closure) hD_vol_pos hκk_top hℓk_top hdens_k
  obtain ⟨c_sep, hc_sep, hsep⟩ := dist_shrunk_fundamentalDomain_ge Φ
  obtain ⟨δΦ, hδΦ_pos, hδΦ⟩ := Metric.isOpen_singleton_iff.mp (isOpen_discrete ({0} : Set Φ))
  have hΦ_min (u : Φ) (hu : (u : EuclideanSpace ℝ (Fin d)) ≠ 0) :
      δΦ ≤ ‖(u : EuclideanSpace ℝ (Fin d))‖ := by
    by_contra! hlt; exact hu (congrArg Subtype.val (hδΦ u (by simpa [dist_eq_norm] using hlt)))
  let SΦ : ℝ := ∑' u : Φ, ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ (-s)
  have hmα_top : Tendsto (fun k ↦ (m k : ℝ) * α k) atTop atTop := by
    have hexp : 0 < 1 - ε / (2 * s) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
    refine (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop hexp).comp hm_rtop)).congr fun k ↦ ?_
    have hmk : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm_pos k)
    simp only [α, Function.comp_apply]
    rw [sub_eq_add_neg, Real.rpow_add hmk, Real.rpow_one, Real.rpow_neg hmk.le]; ring
  let err_self (k : ℕ) : ℝ := C * SΦ * (m k : ℝ) ^ (-s)
  let err_cross (k : ℕ) : ℝ := (κ₀ : ℝ) * C * (2 / c_sep) ^ s * SΦ * (m k : ℝ) ^ (-ε / 2)
  have hupper_lim : Tendsto (fun k ↦ minEnergyOn f (κk k) (ℓk k • D) / (κk k : ℝ) +
      1 / (κk k : ℝ) + err_cross k + err_self k) atTop (nhds (fisherEnergyConstant d f ρ)) := by
    have h1 := ((tendsto_rpow_neg_atTop hs_pos).comp hm_rtop).const_mul (C * SΦ)
    have h2 := ((tendsto_rpow_neg_atTop (half_pos hε_pos)).comp hm_rtop).const_mul
      ((κ₀ : ℝ) * C * (2 / c_sep) ^ s * SΦ)
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp hκk_top)
    simpa [err_self, err_cross, neg_div] using ((hfish.add h3).add h2).add h1
  refine ge_of_tendsto hupper_lim ?_
  filter_upwards [hm_rtop.eventually (eventually_ge_atTop (R₀ / δΦ)),
    hmα_top.eventually (eventually_ge_atTop (R₀ / (c_sep * δΦ)))] with k hmk_big hmα_big
  have hmk_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm_pos k)
  have : NeZero (m k : ℝ) := ⟨hmk_pos.ne'⟩
  have hmΦ_le : (m k : ℝ) • Φ ≤ Λ := (natCast_smul_le Φ (m k)).trans hΦΛ
  obtain ⟨κ', ωk, hωk⟩ := exists_isCosetReps_of_le hmΦ_le
  obtain ⟨hκ'_pos, hκ'_eq⟩ := card_eq_covolume_div_of_isCosetReps hmΦ_le hωk
  have hκ'_eq_κk : κ' = κk k := by
    exact_mod_cast (show (κ' : ℝ) = (κk k : ℝ) by
      rw [hκ'_eq, ZLattice.covolume_natCast_smul Φ (m k) volume, finrank_euclideanSpace_fin]
      simp only [κk, Nat.cast_mul, Nat.cast_pow, hκ₀_eq]; ring)
  subst hκ'_eq_κk
  have havg_ωk := periodictoaverage hd hκ'_pos ((m k : ℝ) • Φ) ωk hf'
  rw [periodicConfig_eq_latticeConfig_of_isCosetReps hmΦ_le hωk] at havg_ωk
  have hEΛ_eq := tendsto_nhds_unique (latticeConfig_hasAverageEnergy hd Λ hf') havg_ωk
  obtain ⟨θk, hθk_mem, hθk_lt⟩ :=
    exists_config_near_minEnergyOn (f := f) (X := ℓk k • D) (Or.inr hD_ne.smul_set) zero_lt_one
  obtain ⟨hper_le, hself_le⟩ := periodize_smul_tail_bounds Φ hf_nn hs hC hR₀ hdecay hc_sep hδΦ_pos
    hΦ_min hsep (hm_pos k) (hα_pos k) (lt_of_le_of_lt (hα_le_half k) (by norm_num)) hmk_big
    hmα_big θk hθk_mem
  have hκk_pos : (0 : ℝ) < κk k := Nat.cast_pos.mpr hκ'_pos
  have hcross_eq : (1 / (κk k : ℝ)) * ((κk k : ℝ) ^ 2 *
      (C * (c_sep * (m k : ℝ) * α k) ^ (-s) * SΦ)) = err_cross k := by
    have hα_pow : (c_sep * (m k : ℝ) * α k) ^ (-s) =
        (2 / c_sep) ^ s * (m k : ℝ) ^ (ε / 2 - s) := by
      have hα_eq : c_sep * (m k : ℝ) * α k = (2 / c_sep)⁻¹ * (m k : ℝ) ^ (1 - ε / (2 * s)) := by
        simp only [α]; rw [sub_eq_add_neg, Real.rpow_add hmk_pos, Real.rpow_one,
          Real.rpow_neg hmk_pos.le, inv_div]; ring
      rw [hα_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hmk_pos.le _),
        ← Real.rpow_mul hmk_pos.le, Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity), inv_inv]
      congr 2; field_simp [hs_pos.ne']; ring
    rw [hα_pow]; simp only [err_cross, κk, Nat.cast_mul, Nat.cast_pow]; field_simp [hκk_pos.ne']
    rw [mul_comm _ SΦ]; congr 1
    rw [← Real.rpow_natCast (m k : ℝ) d, ← Real.rpow_add hmk_pos]; congr 1; simp only [ε]; ring
  rw [hEΛ_eq]
  calc (1 / (κk k : ℝ)) * (periodicEnergy (periodizePotential f ((m k : ℝ) • Φ)) ωk +
          (κk k : ℝ) * ∑' v : {v : ↥((m k : ℝ) • Φ) // (v : EuclideanSpace ℝ (Fin d)) ≠ 0},
            f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2))
      = (1 / (κk k : ℝ)) * periodicEnergy (periodizePotential f ((m k : ℝ) • Φ)) ωk +
          ∑' v : {v : ↥((m k : ℝ) • Φ) // (v : EuclideanSpace ℝ (Fin d)) ≠ 0},
            f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by field_simp [hκk_pos.ne']
    _ ≤ (1 / (κk k : ℝ)) * (configEnergy f θk +
          (κk k : ℝ) ^ 2 * (C * (c_sep * (m k : ℝ) * α k) ^ (-s) * SΦ)) + err_self k :=
          add_le_add (mul_le_mul_of_nonneg_left (((hm_mem k).2 (κk k) ωk hωk θk).trans hper_le)
            (by positivity)) hself_le
    _ = configEnergy f θk / (κk k : ℝ) + err_cross k + err_self k := by
          rw [mul_add, hcross_eq]; ring
    _ ≤ (minEnergyOn f (κk k) (ℓk k • D) + 1) / (κk k : ℝ) + err_cross k + err_self k :=
          add_le_add (add_le_add (div_le_div_of_nonneg_right hθk_lt.le hκk_pos.le) le_rfl) le_rfl
    _ = minEnergyOn f (κk k) (ℓk k • D) / (κk k : ℝ) + 1 / (κk k : ℝ) +
          err_cross k + err_self k := by rw [add_div]

/-- Equivalence of infinite-configuration `f`-optimality of a full lattice `Λ` with periodic
coset-representative `F_{f, Φ}`-optimality over all full-rank sublattices `Φ ≤ Λ` and with
periodic optimality along an infinite scaling sequence `m • Φ`. -/
theorem defnequivalences {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {f : ℝ → ℝ} (hf : IsRapidDecay d f) :
    List.TFAE [
      IsInfiniteOptimal f (ZLattice.covolume Λ volume)⁻¹ (latticeConfig Λ),
      ∀ (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Φ],
        IsZLattice ℝ Φ → Φ ≤ Λ → ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin d)),
          IsCosetReps Φ Λ ω → IsOptimalConfig (periodizePotential f Φ) ω,
      ∃ (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (_ : DiscreteTopology Φ),
        IsZLattice ℝ Φ ∧ Φ ≤ Λ ∧
          {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin d)),
            IsCosetReps ((m : ℝ) • Φ) Λ ω →
              IsOptimalConfig (periodizePotential f ((m : ℝ) • Φ)) ω}.Infinite] := by
  tfae_have 1 → 2 := by
    rintro ⟨E, _, hE_avg, hE_le⟩ Φ _ hΦ_lat hΦΛ κ ω hω ω'
    obtain ⟨hκ_pos, hκ_eq⟩ := card_eq_covolume_div_of_isCosetReps hΦΛ hω
    have hκ_rpos : (0 : ℝ) < κ := Nat.cast_pos.mpr hκ_pos
    have hdens_eq : (κ : ℝ) / ZLattice.covolume Φ volume = (ZLattice.covolume Λ volume)⁻¹ := by
      rw [hκ_eq]; field_simp [(ZLattice.covolume_pos Φ volume).ne']
    have havg_ω := periodictoaverage hd hκ_pos Φ ω hf
    rw [periodicConfig_eq_latticeConfig_of_isCosetReps hΦΛ hω] at havg_ω
    have havg_ω' := periodictoaverage hd hκ_pos Φ ω' hf
    have hle := hE_le (periodicConfig Φ ω') (hdens_eq ▸ periodicConfig_hasDensity hd Φ ω')
    rw [tendsto_nhds_unique hE_avg havg_ω, havg_ω'.lowerEnergy_eq, EReal.coe_le_coe_iff] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hκ_rpos.le
    rw [← mul_assoc, mul_one_div_cancel hκ_rpos.ne', one_mul,
      ← mul_assoc, mul_one_div_cancel hκ_rpos.ne', one_mul] at hmul; linarith
  tfae_have 2 → 3 := fun h2 ↦ ⟨Λ, inferInstance, inferInstance, le_rfl,
    (Set.Ici_infinite 1).mono fun m hm ↦ by
      have hm_pos : 0 < m := hm; have : NeZero (m : ℝ) := ⟨Nat.cast_ne_zero.mpr hm_pos.ne'⟩
      exact ⟨hm_pos, fun κ ω hω ↦ h2 ((m : ℝ) • Λ) inferInstance (natCast_smul_le Λ m) κ ω hω⟩⟩
  tfae_have 3 → 1 := fun ⟨Φ, hΦd, _, hΦΛ, hS_inf⟩ ↦
    let _ := hΦd; isInfiniteOptimal_of_infinite_scalings hd Λ Φ hΦΛ hf hS_inf
  tfae_finish

/-- A full lattice `Λ` in `ℝ^d` (`d ≥ 1`) is universally optimal in the periodic
coset-representative sense iff `latticeConfig Λ` is universally optimal as an infinite
configuration of density `(covolume Λ)⁻¹`. -/
theorem isUniversallyOptimalLattice_iff_isInfiniteUniversallyOptimal {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    IsUniversallyOptimalLattice Λ ↔
      IsInfiniteUniversallyOptimal (ZLattice.covolume Λ volume)⁻¹ (latticeConfig Λ) := by
  rw [isUniversallyOptimalLattice_iff, isInfiniteUniversallyOptimal_iff]
  refine ⟨fun h a ha ↦ ((defnequivalences hd Λ (isRapidDecay_exp d ha)).out 1 2).mpr
    fun Φ hΦd hΦ hΦΛ κ ω hω ↦ ?_, fun h Φ _ hΦ hΦΛ κ ω hω ↦
      (isLatticeUniversallyOptimal_iff Φ ω).mpr fun a ha ↦ ?_⟩
  · have : DiscreteTopology Φ := hΦd
    simpa [funext (gaussianPeriodicPotential_def a Φ)] using
      (isLatticeUniversallyOptimal_iff Φ ω).mp (h Φ hΦ hΦΛ κ ω hω) a ha
  · have hiff := (defnequivalences hd Λ (isRapidDecay_exp d ha)).out 1 2
    simpa [funext (gaussianPeriodicPotential_def a Φ)] using hiff.mp (h a ha) Φ hΦ hΦΛ κ ω hω

/-- Scaling criterion for universal optimality of a lattice: if `Φ ≤ Λ` is a full-rank sublattice
and `Λ / m` yields a `Φ`-universally optimal coset-representative configuration for infinitely many
`m : ℕ`, then `Λ` is a universally optimal lattice. -/
theorem isUniversallyOptimalLattice_of_infinite_scalings {d : ℕ} (hd : 1 ≤ d)
    {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology Φ] [IsZLattice ℝ Φ] [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΦΛ : Φ ≤ Λ)
    (hinf : {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin d)),
      IsCosetReps Φ ((m : ℝ)⁻¹ • Λ) ω → IsLatticeUniversallyOptimal Φ ω}.Infinite) :
    IsUniversallyOptimalLattice Λ := by
  rw [isUniversallyOptimalLattice_iff_isInfiniteUniversallyOptimal hd Λ,
    isInfiniteUniversallyOptimal_iff]; intro a ha
  have hiff := (defnequivalences hd Λ (isRapidDecay_exp d ha)).out 1 3
  refine hiff.mpr ⟨Φ, inferInstance, inferInstance, hΦΛ, Set.Infinite.mono ?_ hinf⟩
  rintro m ⟨hm_pos, hm_opt⟩; refine ⟨hm_pos, fun κ ω hω ↦ ?_⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let ωs : Fin κ → EuclideanSpace ℝ (Fin d) := fun i ↦ (m : ℝ)⁻¹ • ω i
  have hωs : IsCosetReps Φ ((m : ℝ)⁻¹ • Λ) ωs := by
    rw [isCosetReps_iff] at hω ⊢
    refine ⟨fun i ↦ Submodule.smul_mem_pointwise_smul _ _ _ (hω.1 i), fun x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨i₀, hi₀, huniq⟩ := hω.2 y hy
    refine ⟨i₀, ?_, fun j hj ↦ huniq j ?_⟩
    · obtain ⟨u, hu, heq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hi₀
      rwa [show (m : ℝ)⁻¹ • y - ωs i₀ = u by simp [ωs, ← smul_sub, ← heq, inv_smul_smul₀ hm_ne]]
    · dsimp only; rw [show y - ω j = (m : ℝ) • ((m : ℝ)⁻¹ • y - ωs j) by
        simp [ωs, smul_sub, smul_inv_smul₀ hm_ne]]
      exact Submodule.smul_mem_pointwise_smul _ _ _ hj
  have hopt_s := (isLatticeUniversallyOptimal_iff Φ ωs).mp (hm_opt κ ωs hωs)
    (a * (m : ℝ) ^ 2) (by positivity)
  rw [isOptimalConfig_iff] at hopt_s ⊢; intro ω'
  have hE (τ : Fin κ → EuclideanSpace ℝ (Fin d)) :
      periodicEnergy (gaussianPeriodicPotential (a * (m : ℝ) ^ 2) Φ)
        (fun i ↦ (m : ℝ)⁻¹ • τ i) =
      periodicEnergy (periodizePotential (fun r ↦ Real.exp (-a * r)) ((m : ℝ) • Φ)) τ := by
    rw [periodicEnergy_def, periodicEnergy_def]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← smul_sub, gaussianPeriodicPotential_scale hm_ne, gaussianPeriodicPotential_def]
  simpa only [ωs, hE ω, hE ω'] using hopt_s (fun i ↦ (m : ℝ)⁻¹ • ω' i)

end DefnEquivalences

end

end Papers.arxiv_2307_15822
