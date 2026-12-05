module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08655.CovariantDerivations
public import Papers.arxiv_2301_08655.WeightedGNS

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Covariant Implementations, Explicit Formula, and Core Theorem

Formalizes Section 3.3–3.5 of *Implementations of Derivations on the Quantum Annulus*
(`arXiv:2301.08655`):

* Rotation covariance of `tauWeight` (`tauWeight_rotAut`) and `leftMulRep` (`leftMulRep_rotAut`),
  identification of `annulusToWeightedFourier '' 𝒜` with `weightedLaurentSubmodule`
  (`range_annulusToWeightedFourier_laurent`), and the inclusion `weightedLaurentInclusion`.
* Covariant weighted implementations (`IsCovariantWeightedImpl`, `toDerivationImplementation`),
  `AlphaCondition`, explicit formula `weightedDerivOp`, and characterization
  `eq_weightedDerivOp_of_isCovariantWeightedImpl`.
* Ratio sequence `muOfRatio`, Fourier mode decomposition `modeD` and `modeD00`
  (`weightedDerivOp_apply_mode`, `weightedDerivOp_eq_sum`), closability, the core theorem
  `\bar D = \bar D_{00}` (`modeD00_closure_eq_modeD_closure`,
  `weightedDerivOp00_closure_eq_weightedDerivOp_closure`) via a linear tent-ramp cutoff, and
  mode-wise domain characterization `modeD_closure_apply_mode`.

## Source correspondence

* `Implem_Der_Annulus.tex` (Sections 3.3–3.5, lines 270–372):
  * Covariance & `𝒜` in `H_w` (lines 278–304): `tauWeight_rotAut`, `leftMulRep_rotAut`,
    `range_annulusToWeightedFourier_laurent`, `weightedLaurentInclusion`.
  * Covariant implementations & `\label{D_formula}` (lines 305–325): `IsCovariantWeightedImpl`,
    `AlphaCondition`, `weightedDerivOp`, `eq_weightedDerivOp_of_isCovariantWeightedImpl`.
  * Ratio sequence `μ` & `\label{D_decomp}` (lines 331–362): `muOfRatio`, `modeD`, `modeD00`,
    `weightedDerivOp_apply_mode`, `weightedDerivOp_eq_sum`.
  * Core theorem `\bar D = \bar D_{00}` (lines 367–372): `isClosable_modeD`,
    `isClosable_weightedDerivOp`, `modeD00_closure_eq_modeD_closure`,
    `weightedDerivOp00_closure_eq_weightedDerivOp_closure`, `modeD_closure_apply_mode`.

## Formalization notes

* On line 371 of `Implem_Der_Annulus.tex`, the proof of `\bar D = \bar D_{00}` approximates `1`
  by sharp characteristic indicators `χ_N` of `[-N, N]`, whose discrete derivative jumps by `±1` at
  `±N` and leaves boundary terms `w'(±N) |β(±N)|^2` that need not vanish for arbitrary summable
  weights `w'`. Replacing `χ_N` with the linear tent-ramp cutoff
  `φ_N(l) = max 0 (min 1 (2 - |l|/N))` controls `|β(l)| |φ_N(l) - φ_N(l + 1)| ≤ 3 c₂` uniformly
  and closes the proof by dominated convergence for every summable positive weight `w'`.
-/

public section

open Complex ContinuousLinearMap Filter Finset Topology
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2301_08655

section CovarianceAndLaurent

/-- Rotation invariance of `tauWeight`: `τ_w(ρ_θ(a)) = τ_w(a)`. -/
theorem tauWeight_rotAut (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (θ : ℝ)
    (a : quantumAnnulusAlg) : tauWeight w hw (rotAut θ a) = tauWeight w hw a :=
  tauWeight_conj_rotDiag w hw θ (rotDiag_def θ).choose (rotDiag_def (-θ)).choose a (rotAut θ a)
    ((rotAut_coe θ a).trans <| congrArg₂ (fun X Y ↦ X * (a : L2Z →L[ℂ] L2Z) * Y)
      (rotDiag_def θ).choose_spec (rotDiag_def (-θ)).choose_spec)

/-- Covariance of `leftMulRep`: `π_w(ρ_θ(a)) = V_θ^w π_w(a) (V_θ^w)⁻¹`. -/
theorem leftMulRep_rotAut (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (θ : ℝ)
    (a : quantumAnnulusAlg) :
    leftMulRep w hw (rotAut θ a) =
      (rotUnitary w hw.pos θ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        leftMulRep w hw a ∘L
        (rotUnitary w hw.pos θ).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  leftMulRep_conj_rotDiag w hw θ (rotDiag_def θ).choose (rotDiag_def (-θ)).choose a (rotAut θ a)
    ((rotAut_coe θ a).trans <| congrArg₂ (fun X Y ↦ X * (a : L2Z →L[ℂ] L2Z) * Y)
      (rotDiag_def θ).choose_spec (rotDiag_def (-θ)).choose_spec)

/-- `annulusToWeightedFourier w hw` is injective because `tauWeight w hw` is faithful. -/
theorem annulusToWeightedFourier_injective (w : ℤ → ℝ) (hw : IsSummablePosWeight w) :
    Function.Injective (annulusToWeightedFourier w hw) := by
  rw [injective_iff_map_eq_zero]; intro a ha
  have hsq : ((‖annulusToWeightedFourier w hw a‖ ^ 2 : ℝ) : ℂ) = tauWeight w hw (star a * a) := by
    rw [norm_annulusToWeightedFourier_sq, tauWeight_star_mul_self]
  rw [ha, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero] at hsq
  exact (isFaithfulPositiveFunctional_def _).mp (faithful_tauWeight w hw) a hsq.symm

/-- The image of `laurentAnnulusSubalg` under `annulusToWeightedFourier w hw` equals
`weightedLaurentSubmodule w hw.pos`. -/
theorem range_annulusToWeightedFourier_laurent (w : ℤ → ℝ) (hw : IsSummablePosWeight w) :
    Submodule.map (annulusToWeightedFourier w hw).toLinearMap laurentAnnulusSubalg.toSubmodule =
      weightedLaurentSubmodule w hw.pos := by
  ext f; simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact annulusToWeightedFourier_laurent_mem w hw ⟨a, ha⟩
  · intro hf
    obtain ⟨⟨s, hs⟩, hconst⟩ := (mem_weightedLaurentSubmodule_iff w hw.pos f).mp hf
    refine ⟨∑ n ∈ s, shiftPowAnnulus n * diagAnnulus (hconst n).isConvergentSeq,
      laurentAnnulusSubalg.sum_mem fun n _ ↦
        shiftPow_mul_diagAnnulus_mem_laurent n (hconst n), ?_⟩
    rw [map_sum]
    have hterm (n : ℤ) :
        annulusToWeightedFourier w hw (shiftPowAnnulus n * diagAnnulus (hconst n).isConvergentSeq) =
          weightedModeSingle w hw.pos n (f n) := by
      refine (annulusToWeightedFourier_shiftPow_mul_diagAnnulus w hw n
        (hconst n).isConvergentSeq (WeightedSeqSpace.hasSum_norm_sq (f n)).summable).trans ?_
      congr 1; ext l; simp
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
    ext m l; simp only [lp.coeFn_sum, Finset.sum_apply, weightedModeSingle_apply]
    change (∑ n ∈ s, if m = n then f n else 0) l = f m l
    rw [Finset.sum_ite_eq s m fun n ↦ f n]
    by_cases hm : m ∈ s <;> [simp [hm]; simp [hm, hs m hm]]

private theorem exists_laurent_annulusToWeightedFourier (w : ℤ → ℝ)
    (hw : IsSummablePosWeight w) {f : WeightedFourierSpace w hw.pos}
    (hf : f ∈ weightedLaurentSubmodule w hw.pos) :
    ∃ b : laurentAnnulusSubalg, annulusToWeightedFourier w hw (b : quantumAnnulusAlg) = f := by
  obtain ⟨b, hb, hbf⟩ := Submodule.mem_map.mp
    ((range_annulusToWeightedFourier_laurent w hw).symm ▸ hf)
  exact ⟨⟨b, hb⟩, hbf⟩

private theorem summable_weighted_sq_of_bounded {w : ℤ → ℝ} (hw : IsSummablePosWeight w)
    {c : ℤ → ℂ} (hc : ∃ C : ℝ, ∀ l : ℤ, ‖c l‖ ≤ C) : Summable fun l : ℤ ↦ w l * ‖c l‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hc
  refine (hw.summable.mul_right (C ^ 2)).of_norm_bounded fun l ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (hw.pos l).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC l) 2) (hw.pos l).le

private theorem memℓp_of_finSupport {E : ℤ → Type*} [∀ n, NormedAddCommGroup (E n)]
    (g : ∀ n, E n) {s : Finset ℤ} (hs : ∀ n, n ∉ s → g n = 0) : Memℓp g 2 := by
  let v : lp E 2 := ∑ n ∈ s, lp.single 2 n (g n)
  have hv : g = fun n ↦ v n := by
    ext n; simp only [v, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
    by_cases hn : n ∈ s
    · rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn.symm]) (fun h ↦ (h hn).elim)]; simp
    · rw [hs n hn, Finset.sum_eq_zero]; intro k hk; simp [show n ≠ k by rintro rfl; exact hn hk]
  exact hv ▸ lp.memℓp v

private noncomputable def weightedLaurentInclusionMode (w w' : ℤ → ℝ)
    (hw : IsSummablePosWeight w) (hw' : IsSummablePosWeight w')
    (f : weightedLaurentSubmodule w hw.pos) (n : ℤ) : WeightedSeqSpace w' hw'.pos :=
  WeightedSeqSpace.ofSummable w' hw'.pos (fun l ↦ (f : WeightedFourierSpace w hw.pos) n l)
    (summable_weighted_sq_of_bounded hw'
      (((mem_weightedLaurentSubmodule_iff w hw.pos _).mp f.2).2 n).bounded)

private theorem weightedLaurentInclusionMode_apply (w w' : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (hw' : IsSummablePosWeight w') (f : weightedLaurentSubmodule w hw.pos) (n l : ℤ) :
    weightedLaurentInclusionMode w w' hw hw' f n l = (f : WeightedFourierSpace w hw.pos) n l :=
  WeightedSeqSpace.ofSummable_apply _ _ _ _ l

/-- Canonical inclusion of `weightedLaurentSubmodule w hw.pos` into
`WeightedFourierSpace w' hw'.pos` preserving all Fourier mode coordinates. -/
noncomputable def weightedLaurentInclusion (w w' : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (hw' : IsSummablePosWeight w') :
    weightedLaurentSubmodule w hw.pos →ₗ[ℂ] WeightedFourierSpace w' hw'.pos where
  toFun f := ⟨weightedLaurentInclusionMode w w' hw hw' f,
    memℓp_of_finSupport (weightedLaurentInclusionMode w w' hw hw' f)
      (s := ((mem_weightedLaurentSubmodule_iff w hw.pos _).mp f.2).1.choose) fun n hn ↦ by
        ext l; rw [weightedLaurentInclusionMode_apply,
          ((mem_weightedLaurentSubmodule_iff w hw.pos _).mp f.2).1.choose_spec n hn]; rfl⟩
  map_add' _ _ := by ext n l; simp only [weightedLaurentInclusionMode_apply, Submodule.coe_add,
    lp.coeFn_add, Pi.add_apply, WeightedSeqSpace.add_apply]
  map_smul' _ _ := by ext n l; simp only [weightedLaurentInclusionMode_apply, SetLike.val_smul,
    lp.coeFn_smul, Pi.smul_apply, WeightedSeqSpace.smul_apply, RingHom.id_apply]

/-- Mode-wise evaluation of `weightedLaurentInclusion`. -/
@[simp] theorem weightedLaurentInclusion_apply_mode (w w' : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (hw' : IsSummablePosWeight w') (f : weightedLaurentSubmodule w hw.pos) (n l : ℤ) :
    (weightedLaurentInclusion w w' hw hw' f n) l = (f : WeightedFourierSpace w hw.pos) n l :=
  weightedLaurentInclusionMode_apply w w' hw hw' f n l

/-- `weightedLaurentInclusion` lands in `weightedLaurentSubmodule w' hw'.pos`. -/
theorem weightedLaurentInclusion_mem (w w' : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (hw' : IsSummablePosWeight w') (f : weightedLaurentSubmodule w hw.pos) :
    weightedLaurentInclusion w w' hw hw' f ∈ weightedLaurentSubmodule w' hw'.pos := by
  obtain ⟨⟨s, hs⟩, hconst⟩ := (mem_weightedLaurentSubmodule_iff w hw.pos _).mp f.2
  refine (mem_weightedLaurentSubmodule_iff w' hw'.pos _).mpr
    ⟨⟨s, fun n hn ↦ by ext l; simp [hs n hn]⟩, fun n ↦ ?_⟩
  simpa only [weightedLaurentInclusion_apply_mode] using hconst n

/-- `weightedLaurentInclusion` intertwines `annulusToWeightedFourier w hw` and
`annulusToWeightedFourier w' hw'` on `laurentAnnulusSubalg`. -/
@[simp] theorem weightedLaurentInclusion_annulusToWeightedFourier (w w' : ℤ → ℝ)
    (hw : IsSummablePosWeight w) (hw' : IsSummablePosWeight w') (a : laurentAnnulusSubalg) :
    weightedLaurentInclusion w w' hw hw'
        ⟨annulusToWeightedFourier w hw (a : quantumAnnulusAlg),
          annulusToWeightedFourier_laurent_mem w hw a⟩ =
      annulusToWeightedFourier w' hw' (a : quantumAnnulusAlg) := by ext n l; simp

/-- Every `a ∈ 𝒜` preserves `weightedLaurentSubmodule w hw.pos` under `leftMulRep w hw`. -/
theorem leftMulRep_laurent_mem (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (a : laurentAnnulusSubalg)
    {f : WeightedFourierSpace w hw.pos} (hf : f ∈ weightedLaurentSubmodule w hw.pos) :
    leftMulRep w hw (a : quantumAnnulusAlg) f ∈ weightedLaurentSubmodule w hw.pos := by
  obtain ⟨b, rfl⟩ := exists_laurent_annulusToWeightedFourier w hw hf
  rw [leftMulRep_annulusToWeightedFourier]; exact annulusToWeightedFourier_laurent_mem w hw (a * b)

/-- `weightedLaurentInclusion` intertwines `leftMulRep w hw a` and `leftMulRep w' hw' a`
for every `a ∈ 𝒜`. -/
theorem weightedLaurentInclusion_leftMulRep (w w' : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (hw' : IsSummablePosWeight w') (a : laurentAnnulusSubalg)
    (f : weightedLaurentSubmodule w hw.pos) :
    weightedLaurentInclusion w w' hw hw'
        ⟨leftMulRep w hw (a : quantumAnnulusAlg) (f : WeightedFourierSpace w hw.pos),
          leftMulRep_laurent_mem w hw a f.2⟩ =
      leftMulRep w' hw' (a : quantumAnnulusAlg) (weightedLaurentInclusion w w' hw hw' f) := by
  obtain ⟨b, hbf⟩ := exists_laurent_annulusToWeightedFourier w hw f.2
  have h2 : weightedLaurentInclusion w w' hw hw' f =
      annulusToWeightedFourier w' hw' (b : quantumAnnulusAlg) := by ext m k; simp [← hbf]
  ext n l; rw [weightedLaurentInclusion_apply_mode]
  change leftMulRep w hw (a : quantumAnnulusAlg) (f : WeightedFourierSpace w hw.pos) n l =
    leftMulRep w' hw' (a : quantumAnnulusAlg) (weightedLaurentInclusion w w' hw hw' f) n l
  rw [← hbf, leftMulRep_annulusToWeightedFourier, h2, leftMulRep_annulusToWeightedFourier]
  simp only [annulusToWeightedFourier_apply_mode]

/-- Every `rotUnitary w hw θ` preserves `weightedLaurentSubmodule w hw`. -/
theorem rotUnitary_laurent_mem (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (θ : ℝ)
    {f : WeightedFourierSpace w hw} (hf : f ∈ weightedLaurentSubmodule w hw) :
    rotUnitary w hw θ f ∈ weightedLaurentSubmodule w hw := by
  obtain ⟨⟨s, hs⟩, hconst⟩ := (mem_weightedLaurentSubmodule_iff w hw f).mp hf
  refine (mem_weightedLaurentSubmodule_iff w hw _).mpr
    ⟨⟨s, fun n hn ↦ by ext l; simp [hs n hn]⟩, fun n ↦ ?_⟩
  simpa only [rotUnitary_apply, WeightedSeqSpace.smul_apply] using
    (hconst n).smul (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))

/-- `(rotUnitary w hw θ).symm` preserves `weightedLaurentSubmodule w hw`. -/
theorem rotUnitary_symm_laurent_mem (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (θ : ℝ)
    {f : WeightedFourierSpace w hw} (hf : f ∈ weightedLaurentSubmodule w hw) :
    (rotUnitary w hw θ).symm f ∈ weightedLaurentSubmodule w hw := by
  rw [rotUnitary_symm]; exact rotUnitary_laurent_mem w hw (-θ) hf

end CovarianceAndLaurent

section CovariantWeightedImplementations

/-- A covariant weighted implementation of the covariant derivation `covDeriv β hβ` between
`WeightedFourierSpace w hw.pos` and `WeightedFourierSpace w' hw'.pos` (lines 296–312). -/
structure IsCovariantWeightedImpl {w w' : ℤ → ℝ} (hw : IsSummablePosWeight w)
    (hw' : IsSummablePosWeight w') (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
    (D : WeightedFourierSpace w hw.pos →ₗ.[ℂ] WeightedFourierSpace w' hw'.pos) : Prop where
  /-- Domain of `D` is `weightedLaurentSubmodule w hw.pos`. -/
  domain_eq : D.domain = weightedLaurentSubmodule w hw.pos
  /-- Commutator identity `D (π_w(a) f) - π_{w'}(a) (D f) = π_{w'}(δ_β(a)) i(f)`. -/
  commutator_eq : ∀ (a : laurentAnnulusSubalg) (f : D.domain),
    D ⟨leftMulRep w hw (a : quantumAnnulusAlg) (f : WeightedFourierSpace w hw.pos),
        domain_eq.ge (leftMulRep_laurent_mem w hw a (domain_eq.le f.2))⟩ -
      leftMulRep w' hw' (a : quantumAnnulusAlg) (D f) =
        leftMulRep w' hw' (covDeriv β hβ a : quantumAnnulusAlg)
          (weightedLaurentInclusion w w' hw hw'
            ⟨(f : WeightedFourierSpace w hw.pos), domain_eq.le f.2⟩)
  /-- Rotation covariance `V_θ^{w'} D (V_θ^w)⁻¹ f = e^{i θ} D f`. -/
  rot_covariant : ∀ (θ : ℝ) (f : D.domain),
    rotUnitary w' hw'.pos θ
        (D ⟨(rotUnitary w hw.pos θ).symm (f : WeightedFourierSpace w hw.pos),
          domain_eq.ge (rotUnitary_symm_laurent_mem w hw.pos θ (domain_eq.le f.2))⟩) =
      Complex.exp (Complex.I * (θ : ℂ)) • D f

/-- Definitional characterization of `IsCovariantWeightedImpl`. -/
theorem isCovariantWeightedImpl_def {w w' : ℤ → ℝ} (hw : IsSummablePosWeight w)
    (hw' : IsSummablePosWeight w') (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
    (D : WeightedFourierSpace w hw.pos →ₗ.[ℂ] WeightedFourierSpace w' hw'.pos) :
    IsCovariantWeightedImpl hw hw' β hβ D ↔
      ∃ hdom : D.domain = weightedLaurentSubmodule w hw.pos,
        (∀ (a : laurentAnnulusSubalg) (f : D.domain),
          D ⟨leftMulRep w hw (a : quantumAnnulusAlg) (f : WeightedFourierSpace w hw.pos),
              hdom.ge (leftMulRep_laurent_mem w hw a (hdom.le f.2))⟩ -
            leftMulRep w' hw' (a : quantumAnnulusAlg) (D f) =
              leftMulRep w' hw' (covDeriv β hβ a : quantumAnnulusAlg)
                (weightedLaurentInclusion w w' hw hw'
                  ⟨(f : WeightedFourierSpace w hw.pos), hdom.le f.2⟩)) ∧
        (∀ (θ : ℝ) (f : D.domain),
          rotUnitary w' hw'.pos θ
              (D ⟨(rotUnitary w hw.pos θ).symm (f : WeightedFourierSpace w hw.pos),
                hdom.ge (rotUnitary_symm_laurent_mem w hw.pos θ (hdom.le f.2))⟩) =
            Complex.exp (Complex.I * (θ : ℂ)) • D f) :=
  ⟨fun h ↦ ⟨h.domain_eq, h.commutator_eq, h.rot_covariant⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every `IsCovariantWeightedImpl` packages into a `DerivationImplementation` on
`quantumAnnulusAlg` between `(WeightedFourierSpace w hw.pos, leftMulRep w hw)` and
`(WeightedFourierSpace w' hw'.pos, leftMulRep w' hw')`. -/
noncomputable def IsCovariantWeightedImpl.toDerivationImplementation
    {w w' : ℤ → ℝ} {hw : IsSummablePosWeight w} {hw' : IsSummablePosWeight w'}
    {β : ℤ → ℂ} {hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)}
    {D : WeightedFourierSpace w hw.pos →ₗ.[ℂ] WeightedFourierSpace w' hw'.pos}
    (hD : IsCovariantWeightedImpl hw hw' β hβ D) :
    DerivationImplementation quantumAnnulusAlg laurentAnnulusSubalg (covDeriv β hβ)
      (leftMulRep w hw) (leftMulRep w' hw') where
  domain := D.domain
  dense_domain := hD.domain_eq ▸ dense_weightedLaurentSubmodule w hw.pos
  op := D.toFun
  intertwiner :=
    { toFun := fun f ↦ weightedLaurentInclusion w w' hw hw'
        ⟨(f : WeightedFourierSpace w hw.pos), hD.domain_eq.le f.2⟩
      map_add' := fun _ _ ↦ by ext n l; simp only [weightedLaurentInclusion_apply_mode,
        Submodule.coe_add, lp.coeFn_add, Pi.add_apply, WeightedSeqSpace.add_apply]
      map_smul' := fun _ _ ↦ by ext n l; simp only [weightedLaurentInclusion_apply_mode,
        SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, WeightedSeqSpace.smul_apply,
        RingHom.id_apply] }
  rep_mem_domain := fun a f ↦ hD.domain_eq.ge (leftMulRep_laurent_mem w hw a (hD.domain_eq.le f.2))
  intertwiner_rep := fun a f ↦
    weightedLaurentInclusion_leftMulRep w w' hw hw' a
      ⟨(f : WeightedFourierSpace w hw.pos), hD.domain_eq.le f.2⟩
  commutator_eq := fun a f ↦ hD.commutator_eq a f

/-- Underlying partial linear map of `hD.toDerivationImplementation` equals `D`. -/
@[simp] theorem IsCovariantWeightedImpl.toDerivationImplementation_toLinearPMap
    {w w' : ℤ → ℝ} {hw : IsSummablePosWeight w} {hw' : IsSummablePosWeight w'}
    {β : ℤ → ℂ} {hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)}
    {D : WeightedFourierSpace w hw.pos →ₗ.[ℂ] WeightedFourierSpace w' hw'.pos}
    (hD : IsCovariantWeightedImpl hw hw' β hβ D) :
    hD.toDerivationImplementation.toLinearPMap = D := by cases D; rfl

end CovariantWeightedImplementations

section ExplicitFormulaPrelims

/-- The weighted `ℓ²` compatibility condition `\sum_{l ∈ ℤ} |β(l) - α(l)|² w'(l) < ∞`
(`\label{alpha_condition}`, line 318). -/
def AlphaCondition (w' : ℤ → ℝ) (β α : ℤ → ℂ) : Prop :=
  Summable fun l : ℤ ↦ ‖β l - α l‖ ^ 2 * w' l

/-- Definitional characterization of `AlphaCondition`. -/
theorem alphaCondition_def (w' : ℤ → ℝ) (β α : ℤ → ℂ) :
    AlphaCondition w' β α ↔ Summable fun l : ℤ ↦ ‖β l - α l‖ ^ 2 * w' l := by rfl

/-- Equivalent `w' l * ‖β l - α l‖ ^ 2` summability form of `AlphaCondition`. -/
theorem AlphaCondition.summable_mul_norm_sq {w' : ℤ → ℝ} {β α : ℤ → ℂ}
    (hα : AlphaCondition w' β α) : Summable fun l : ℤ ↦ w' l * ‖β l - α l‖ ^ 2 := by
  simpa only [alphaCondition_def, mul_comm] using hα

/-- Submodule `c₀₀⁺⁺(ℤ) ⊆ ℓ²_w(ℤ)` of eventually constant weighted sequences. -/
noncomputable def eventuallyConstWeightedSubmodule (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    Submodule ℂ (WeightedSeqSpace w hw) where
  carrier := {h : WeightedSeqSpace w hw | IsEventuallyConst (fun l : ℤ ↦ h l)}
  zero_mem' := isEventuallyConst_const 0
  add_mem' hx hy := by simpa only [Set.mem_ofPred_eq, WeightedSeqSpace.add_apply] using hx.add hy
  smul_mem' c {x} hx := by
    simpa only [Set.mem_ofPred_eq, WeightedSeqSpace.smul_apply] using hx.smul c

/-- Membership characterization for `eventuallyConstWeightedSubmodule`. -/
@[simp] theorem mem_eventuallyConstWeightedSubmodule_iff (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (h : WeightedSeqSpace w hw) :
    h ∈ eventuallyConstWeightedSubmodule w hw ↔ IsEventuallyConst (fun l : ℤ ↦ h l) := by rfl

/-- `c00WeightedSubmodule w hw ≤ eventuallyConstWeightedSubmodule w hw`. -/
theorem c00WeightedSubmodule_le_eventuallyConstWeightedSubmodule (w : ℤ → ℝ)
    (hw : ∀ l : ℤ, 0 < w l) :
    c00WeightedSubmodule w hw ≤ eventuallyConstWeightedSubmodule w hw := fun h hh ↦
  ((mem_c00WeightedSubmodule_iff w hw h).mp hh).isEventuallyConst

/-- Ratio sequence `μ : ℤ → ℂ` with `μ(0) = 1` and `μ(l + 1) = (α(l) / β(l)) μ(l)`
(lines 331–335). -/
noncomputable def muOfRatio (β α : ℤ → ℂ) : ℤ → ℂ
  | Int.ofNat n => ∏ k ∈ range n, (α (k : ℤ) / β (k : ℤ))
  | Int.negSucc n => ∏ k ∈ range (n + 1), (β (-(k + 1 : ℤ)) / α (-(k + 1 : ℤ)))

/-- Definitional formula for `muOfRatio`. -/
theorem muOfRatio_def (β α : ℤ → ℂ) (l : ℤ) :
    muOfRatio β α l = match l with
      | Int.ofNat n => ∏ k ∈ range n, (α (k : ℤ) / β (k : ℤ))
      | Int.negSucc n => ∏ k ∈ range (n + 1), (β (-(k + 1 : ℤ)) / α (-(k + 1 : ℤ))) := by rfl

/-- Normalization `muOfRatio β α 0 = 1` (line 335). -/
@[simp] theorem muOfRatio_zero (β α : ℤ → ℂ) : muOfRatio β α 0 = 1 := by
  change ∏ k ∈ range 0, (α (k : ℤ) / β (k : ℤ)) = 1; simp

/-- Nonvanishing of `muOfRatio β α l` when `β` and `α` never vanish. -/
theorem muOfRatio_ne_zero {β α : ℤ → ℂ} (hβ : ∀ l : ℤ, β l ≠ 0) (hα : ∀ l : ℤ, α l ≠ 0)
    (l : ℤ) : muOfRatio β α l ≠ 0 := by
  rcases l with n | n
  · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hα _) (hβ _)
  · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hβ _) (hα _)

/-- One-step recurrence `muOfRatio β α (l + 1) = (α l / β l) * muOfRatio β α l`. -/
theorem muOfRatio_succ {β α : ℤ → ℂ} (hβ : ∀ l : ℤ, β l ≠ 0) (hα : ∀ l : ℤ, α l ≠ 0)
    (l : ℤ) : muOfRatio β α (l + 1) = (α l / β l) * muOfRatio β α l := by
  rcases l with n | (_ | m)
  · change (∏ k ∈ range (n + 1), (α (k : ℤ) / β (k : ℤ))) =
      (α (n : ℤ) / β (n : ℤ)) * ∏ k ∈ range n, (α (k : ℤ) / β (k : ℤ))
    rw [Finset.prod_range_succ, mul_comm]
  · change (1 : ℂ) = (α (-1) / β (-1)) * ∏ k ∈ range 1, (β (-(k + 1 : ℤ)) / α (-(k + 1 : ℤ)))
    simp only [Finset.prod_range_one, Nat.cast_zero, zero_add]
    rw [show -(1 : ℤ) = (-1 : ℤ) by rfl]; field_simp [hβ (-1), hα (-1)]
  · rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
    change (∏ k ∈ range (m + 1), (β (-(k + 1 : ℤ)) / α (-(k + 1 : ℤ)))) =
      (α (Int.negSucc (m + 1)) / β (Int.negSucc (m + 1))) *
        ∏ k ∈ range (m + 2), (β (-(k + 1 : ℤ)) / α (-(k + 1 : ℤ)))
    conv_rhs => rw [Finset.prod_range_succ]
    rw [show -((m + 1 : ℕ) + 1 : ℤ) = Int.negSucc (m + 1) by omega]
    field_simp [hα (Int.negSucc (m + 1)), hβ (Int.negSucc (m + 1))]

/-- Ratio formula `α l = β l * (muOfRatio β α (l + 1) / muOfRatio β α l)` (line 333). -/
theorem alpha_eq_beta_mul_mu_ratio {β α : ℤ → ℂ} (hβ : ∀ l : ℤ, β l ≠ 0)
    (hα : ∀ l : ℤ, α l ≠ 0) (l : ℤ) :
    α l = β l * (muOfRatio β α (l + 1) / muOfRatio β α l) := by
  rw [muOfRatio_succ hβ hα l, mul_div_cancel_right₀ _ (muOfRatio_ne_zero hβ hα l),
    mul_div_cancel₀ _ (hβ l)]

private theorem summable_weighted_norm_sq_add {w' : ℤ → ℝ} (hw' : ∀ l : ℤ, 0 < w' l)
    {f g : ℤ → ℂ} (hf : Summable fun l : ℤ ↦ w' l * ‖f l‖ ^ 2)
    (hg : Summable fun l : ℤ ↦ w' l * ‖g l‖ ^ 2) :
    Summable fun l : ℤ ↦ w' l * ‖f l + g l‖ ^ 2 := by
  refine ((hf.add hg).mul_left 2).of_nonneg_of_le
    (fun l ↦ mul_nonneg (hw' l).le (sq_nonneg _)) fun l ↦ ?_
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f l) (g l)) 2
  have hsq : ‖f l + g l‖ ^ 2 ≤ 2 * (‖f l‖ ^ 2 + ‖g l‖ ^ 2) := by
    nlinarith [sq_nonneg (‖f l‖ - ‖g l‖)]
  exact (mul_le_mul_of_nonneg_left hsq (hw' l).le).trans_eq (by ring)

private theorem summable_weighted_modeD_term {w' : ℤ → ℝ} (hw' : IsSummablePosWeight w')
    {β α : ℤ → ℂ} (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
    (hα : AlphaCondition w' β α) (n : ℤ) {h : ℤ → ℂ} (hh : IsEventuallyConst h) :
    Summable fun l : ℤ ↦ w' l * ‖β (l + n) * h l - α l * h (l + 1)‖ ^ 2 := by
  have heq (l : ℤ) : β (l + n) * h l - α l * h (l + 1) =
      ((β (l + n) - β l) * h l + β l * (h l - h (l + 1))) + (β l - α l) * h (l + 1) := by ring
  simp_rw [heq]
  obtain ⟨Cd, hCd⟩ := (isConvergentSeq_derivDiff hβ n).bounded
  obtain ⟨Ch, hCh⟩ := hh.bounded
  have hs1 : Summable fun l : ℤ ↦ w' l * ‖(β (l + n) - β l) * h l‖ ^ 2 :=
    summable_weighted_sq_of_bounded hw' ⟨Cd * Ch, fun l ↦ by
      rw [norm_mul]
      exact mul_le_mul (hCd l) (hCh l) (norm_nonneg _) ((norm_nonneg _).trans (hCd l))⟩
  have hs2 : Summable fun l : ℤ ↦ w' l * ‖β l * (h l - h (l + 1))‖ ^ 2 := by
    obtain ⟨l₀, cp, cn, hp, hn⟩ := (isEventuallyConst_def h).mp hh
    refine summable_of_ne_finset_zero (s := Icc (-(l₀ + 1 : ℤ)) (l₀ + 1 : ℤ)) fun l hl ↦ ?_
    rw [mem_Icc, not_and_or, not_le] at hl; rcases hl with hlt | hgt
    · rw [hn l (by omega), hn (l + 1) (by omega), sub_self, mul_zero, norm_zero, sq, mul_zero,
        mul_zero]
    · rw [hp l (by omega), hp (l + 1) (by omega), sub_self, mul_zero, norm_zero, sq, mul_zero,
        mul_zero]
  have hs3 : Summable fun l : ℤ ↦ w' l * ‖(β l - α l) * h (l + 1)‖ ^ 2 := by
    refine (hα.summable_mul_norm_sq.mul_left (Ch ^ 2)).of_nonneg_of_le
      (fun l ↦ mul_nonneg (hw'.pos l).le (sq_nonneg _)) fun l ↦ ?_
    rw [norm_mul, mul_pow]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hCh (l + 1)) 2) (sq_nonneg _))
      (hw'.pos l).le).trans_eq (by ring)
  exact summable_weighted_norm_sq_add hw'.pos (summable_weighted_norm_sq_add hw'.pos hs1 hs2) hs3

end ExplicitFormulaPrelims

section ExplicitFormulaAndDecomp

variable (w w' : ℤ → ℝ) (hw : IsSummablePosWeight w) (hw' : IsSummablePosWeight w')
  (β α : ℤ → ℂ) (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
  (hα : AlphaCondition w' β α)

include w w' hw hw' β α hβ hα

/-- The `n`-th Fourier mode operator `D_n : ℓ²_w(ℤ) ⊇ c₀₀⁺⁺(ℤ) → ℓ²_{w'}(ℤ)` given by
`(D_n h)(l) = β(l + n) h(l) - α(l) h(l + 1)` (lines 353–357). -/
noncomputable def modeD (n : ℤ) :
    WeightedSeqSpace w hw.pos →ₗ.[ℂ] WeightedSeqSpace w' hw'.pos where
  domain := eventuallyConstWeightedSubmodule w hw.pos
  toFun :=
    { toFun := fun h ↦ WeightedSeqSpace.ofSummable w' hw'.pos
        (fun l ↦ β (l + n) * h.1 l - α l * h.1 (l + 1))
        (summable_weighted_modeD_term hw' hβ hα n
          ((mem_eventuallyConstWeightedSubmodule_iff w hw.pos _).mp h.2))
      map_add' := fun _ _ ↦ by
        ext l; simp only [WeightedSeqSpace.ofSummable_apply, Submodule.coe_add,
          WeightedSeqSpace.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext l; simp only [WeightedSeqSpace.ofSummable_apply, SetLike.val_smul,
          WeightedSeqSpace.smul_apply, RingHom.id_apply]; ring }

/-- Domain of `modeD` is `eventuallyConstWeightedSubmodule w hw.pos`. -/
@[simp] theorem modeD_domain (n : ℤ) :
    (modeD w w' hw hw' β α hβ hα n).domain = eventuallyConstWeightedSubmodule w hw.pos := by rfl

/-- Membership characterization for `(modeD ... n).domain`. -/
theorem mem_modeD_domain_iff (n : ℤ) (h : WeightedSeqSpace w hw.pos) :
    h ∈ (modeD w w' hw hw' β α hβ hα n).domain ↔ IsEventuallyConst (fun l : ℤ ↦ h l) := by rfl

/-- Coordinate evaluation of `modeD`: `(D_n h)(l) = β(l + n) h(l) - α(l) h(l + 1)`. -/
@[simp] theorem modeD_apply (n : ℤ) (h : (modeD w w' hw hw' β α hβ hα n).domain) (l : ℤ) :
    modeD w w' hw hw' β α hβ hα n h l =
      β (l + n) * (h : WeightedSeqSpace w hw.pos) l -
        α l * (h : WeightedSeqSpace w hw.pos) (l + 1) :=
  WeightedSeqSpace.ofSummable_apply w' hw'.pos _ _ l

omit β α hβ hα in
/-- Expressing `modeD` in terms of `muOfRatio β α` (eq. 355). -/
theorem modeD_apply_eq_muOfRatio {β α : ℤ → ℂ}
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) (hα : AlphaCondition w' β α)
    (hβne : ∀ l : ℤ, β l ≠ 0) (hαne : ∀ l : ℤ, α l ≠ 0) (n : ℤ)
    (h : (modeD w w' hw hw' β α hβ hα n).domain) (l : ℤ) :
    modeD w w' hw hw' β α hβ hα n h l =
      β (l + n) * (h : WeightedSeqSpace w hw.pos) l -
        β l * (muOfRatio β α (l + 1) / muOfRatio β α l) *
          (h : WeightedSeqSpace w hw.pos) (l + 1) := by
  rw [modeD_apply, alpha_eq_beta_mul_mu_ratio hβne hαne l]

/-- Restriction `D_{n,00}` of `modeD` to finitely supported sequences `c₀₀(ℤ)` (line 367). -/
noncomputable def modeD00 (n : ℤ) :
    WeightedSeqSpace w hw.pos →ₗ.[ℂ] WeightedSeqSpace w' hw'.pos :=
  (modeD w w' hw hw' β α hβ hα n).domRestrict (c00WeightedSubmodule w hw.pos)

/-- Definitional formula for `modeD00`. -/
theorem modeD00_def (n : ℤ) : modeD00 w w' hw hw' β α hβ hα n =
    (modeD w w' hw hw' β α hβ hα n).domRestrict (c00WeightedSubmodule w hw.pos) := by rfl

/-- Domain of `modeD00` equals `c00WeightedSubmodule w hw.pos`. -/
@[simp] theorem modeD00_domain (n : ℤ) :
    (modeD00 w w' hw hw' β α hβ hα n).domain = c00WeightedSubmodule w hw.pos := by
  rw [modeD00_def, LinearPMap.domRestrict_domain, modeD_domain]
  exact inf_of_le_left (c00WeightedSubmodule_le_eventuallyConstWeightedSubmodule w hw.pos)

/-- Coordinate evaluation of `modeD00`. -/
@[simp] theorem modeD00_apply (n : ℤ) (h : (modeD00 w w' hw hw' β α hβ hα n).domain) (l : ℤ) :
    modeD00 w w' hw hw' β α hβ hα n h l =
      β (l + n) * (h : WeightedSeqSpace w hw.pos) l -
        α l * (h : WeightedSeqSpace w hw.pos) (l + 1) := by
  have h1 : modeD00 w w' hw hw' β α hβ hα n h = modeD w w' hw hw' β α hβ hα n ⟨h.1, h.2.2⟩ :=
    LinearPMap.domRestrict_apply (y := ⟨h.1, h.2.2⟩) rfl
  rw [h1, modeD_apply]

/-- `modeD00` preserves finitely supported sequences `c₀₀(ℤ)` (line 367). -/
theorem modeD00_mem_c00 (n : ℤ) (h : (modeD00 w w' hw hw' β α hβ hα n).domain) :
    modeD00 w w' hw hw' β α hβ hα n h ∈ c00WeightedSubmodule w' hw'.pos := by
  have hh := (modeD00_domain w w' hw hw' β α hβ hα n).le h.2
  obtain ⟨L₀, hL₀⟩ := (isEventuallyZero_def _).mp ((mem_c00WeightedSubmodule_iff _ _ _).mp hh)
  rw [mem_c00WeightedSubmodule_iff, isEventuallyZero_def]
  refine ⟨L₀ + 1, fun l hl ↦ ?_⟩
  rw [modeD00_apply, hL₀ l (by omega),
    hL₀ (l + 1) (by cases abs_cases l <;> cases abs_cases (l + 1) <;> omega),
    mul_zero, mul_zero, sub_zero]

private noncomputable def weightedDerivOpFun (f : weightedLaurentSubmodule w hw.pos) :
    WeightedFourierSpace w' hw'.pos :=
  let modes : ℤ → WeightedSeqSpace w' hw'.pos := fun m ↦
    modeD w w' hw hw' β α hβ hα (m - 1) ⟨(f : WeightedFourierSpace w hw.pos) (m - 1),
      (mem_modeD_domain_iff w w' hw hw' β α hβ hα (m - 1) _).mpr
        (((mem_weightedLaurentSubmodule_iff w hw.pos _).mp f.2).2 (m - 1))⟩
  ⟨modes, memℓp_of_finSupport modes
    (s := (((mem_weightedLaurentSubmodule_iff w hw.pos _).mp f.2).1.choose).image (· + 1))
    fun m hm ↦ by
      have hm1 : m - 1 ∉ ((mem_weightedLaurentSubmodule_iff w hw.pos _).mp f.2).1.choose :=
        fun hmem ↦ hm (Finset.mem_image.mpr ⟨m - 1, hmem, sub_add_cancel m 1⟩)
      have hz := ((mem_weightedLaurentSubmodule_iff w hw.pos _).mp f.2).1.choose_spec (m - 1) hm1
      ext l; change modeD w w' hw hw' β α hβ hα (m - 1) _ l = 0; rw [modeD_apply]
      change β (l + (m - 1)) * ((f : WeightedFourierSpace w hw.pos) (m - 1) l) -
        α l * ((f : WeightedFourierSpace w hw.pos) (m - 1) (l + 1)) = 0
      rw [hz, WeightedSeqSpace.zero_apply, WeightedSeqSpace.zero_apply, mul_zero, mul_zero,
        sub_zero]⟩

private theorem weightedDerivOpFun_apply (f : weightedLaurentSubmodule w hw.pos) (m l : ℤ) :
    weightedDerivOpFun w w' hw hw' β α hβ hα f m l =
      β (l + (m - 1)) * (f : WeightedFourierSpace w hw.pos) (m - 1) l -
        α l * (f : WeightedFourierSpace w hw.pos) (m - 1) (l + 1) :=
  modeD_apply w w' hw hw' β α hβ hα (m - 1) _ l

/-- The explicit covariant weighted derivation operator
`(D f)_{n + 1}(l) = β(l + n) f_n(l) - α(l) f_n(l + 1)` on `weightedLaurentSubmodule w hw.pos`
(`\label{D_def_ref}`, line 322). -/
noncomputable def weightedDerivOp :
    WeightedFourierSpace w hw.pos →ₗ.[ℂ] WeightedFourierSpace w' hw'.pos where
  domain := weightedLaurentSubmodule w hw.pos
  toFun :=
    { toFun := weightedDerivOpFun w w' hw hw' β α hβ hα
      map_add' := fun _ _ ↦ by
        ext m l
        simp only [lp.coeFn_add, Pi.add_apply, WeightedSeqSpace.add_apply,
          weightedDerivOpFun_apply, Submodule.coe_add]
        ring
      map_smul' := fun _ _ ↦ by
        ext m l
        simp only [lp.coeFn_smul, Pi.smul_apply, WeightedSeqSpace.smul_apply,
          RingHom.id_apply, weightedDerivOpFun_apply, SetLike.val_smul]
        ring }

/-- Domain of `weightedDerivOp` equals `weightedLaurentSubmodule w hw.pos`. -/
@[simp] theorem weightedDerivOp_domain :
    (weightedDerivOp w w' hw hw' β α hβ hα).domain = weightedLaurentSubmodule w hw.pos := by rfl

/-- Coordinate evaluation of `weightedDerivOp` at mode `m` and lattice site `l`. -/
theorem weightedDerivOp_apply (f : (weightedDerivOp w w' hw hw' β α hβ hα).domain) (m l : ℤ) :
    weightedDerivOp w w' hw hw' β α hβ hα f m l =
      β (l + (m - 1)) * (f : WeightedFourierSpace w hw.pos) (m - 1) l -
        α l * (f : WeightedFourierSpace w hw.pos) (m - 1) (l + 1) :=
  weightedDerivOpFun_apply w w' hw hw' β α hβ hα f m l

/-- Coordinate evaluation of `weightedDerivOp` at shifted mode `n + 1` and lattice site `l`. -/
@[simp] theorem weightedDerivOp_apply_succ (f : (weightedDerivOp w w' hw hw' β α hβ hα).domain)
    (n l : ℤ) :
    weightedDerivOp w w' hw hw' β α hβ hα f (n + 1) l =
      β (l + n) * (f : WeightedFourierSpace w hw.pos) n l -
        α l * (f : WeightedFourierSpace w hw.pos) n (l + 1) := by
  rw [weightedDerivOp_apply, add_sub_cancel_right]

/-- Mode-wise Fourier decomposition `(D f)_{n + 1} = D_n f_n`
(`\label{D_decomp}`, lines 348–358). -/
theorem weightedDerivOp_apply_mode (f : (weightedDerivOp w w' hw hw' β α hβ hα).domain) (n : ℤ)
    (hfn : (f : WeightedFourierSpace w hw.pos) n ∈
      (modeD w w' hw hw' β α hβ hα n).domain :=
      (mem_modeD_domain_iff w w' hw hw' β α hβ hα n _).mpr
        (((mem_weightedLaurentSubmodule_iff w hw.pos _).mp
          ((weightedDerivOp_domain w w' hw hw' β α hβ hα).le f.2)).2 n)) :
    weightedDerivOp w w' hw hw' β α hβ hα f (n + 1) =
      modeD w w' hw hw' β α hβ hα n ⟨(f : WeightedFourierSpace w hw.pos) n, hfn⟩ := by
  ext l; rw [weightedDerivOp_apply_succ, modeD_apply]

/-- Finite-sum Fourier decomposition `D f = ∑ n ∈ s, V^{n + 1} (D_n f_n)(L)`
(`\label{D_decomp}`, line 351). -/
theorem weightedDerivOp_eq_sum (f : (weightedDerivOp w w' hw hw' β α hβ hα).domain)
    (s : Finset ℤ) (hs : ∀ n : ℤ, n ∉ s → (f : WeightedFourierSpace w hw.pos) n = 0) :
    weightedDerivOp w w' hw hw' β α hβ hα f =
      ∑ n ∈ s, weightedModeSingle w' hw'.pos (n + 1)
        (modeD w w' hw hw' β α hβ hα n ⟨(f : WeightedFourierSpace w hw.pos) n,
          (mem_modeD_domain_iff w w' hw hw' β α hβ hα n _).mpr
            (((mem_weightedLaurentSubmodule_iff w hw.pos _).mp
              ((weightedDerivOp_domain w w' hw hw' β α hβ hα).le f.2)).2 n)⟩) := by
  ext m; simp only [lp.coeFn_sum, Finset.sum_apply, weightedModeSingle_apply]
  have hfmem (n : ℤ) := (mem_modeD_domain_iff w w' hw hw' β α hβ hα n _).mpr
    (((mem_weightedLaurentSubmodule_iff w hw.pos _).mp
      ((weightedDerivOp_domain w w' hw hw' β α hβ hα).le f.2)).2 n)
  have hterm : ∀ n ∈ s,
      (if m = n + 1 then modeD w w' hw hw' β α hβ hα n
        ⟨(f : WeightedFourierSpace w hw.pos) n, hfmem n⟩ else 0) =
      if m - 1 = n then weightedDerivOp w w' hw hw' β α hβ hα f m else 0 := fun n _ ↦ by
    by_cases hmn : m - 1 = n
    · have hm : m = n + 1 := by omega
      rw [ite_eq_left_iff.mpr (absurd hm), ite_eq_left_iff.mpr (absurd hmn), hm,
        weightedDerivOp_apply_mode]
    · have hm : m ≠ n + 1 := by omega
      simp [hm, hmn]
  have hsum : (∑ n ∈ s, if m = n + 1 then modeD w w' hw hw' β α hβ hα n
      ⟨(f : WeightedFourierSpace w hw.pos) n, hfmem n⟩ else 0) =
      if m - 1 ∈ s then weightedDerivOp w w' hw hw' β α hβ hα f m else 0 :=
    (Finset.sum_congr rfl hterm).trans
      (Finset.sum_ite_eq s (m - 1) fun _ ↦ weightedDerivOp w w' hw hw' β α hβ hα f m)
  rw [hsum]
  by_cases hm : m - 1 ∈ s
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    rw [weightedDerivOp_apply, hs (m - 1) hm, WeightedSeqSpace.zero_apply,
      WeightedSeqSpace.zero_apply, mul_zero, mul_zero, sub_zero, WeightedSeqSpace.zero_apply]

omit w' hw' β α hβ hα in
private theorem leftMulRep_shiftPow_mul_diagAnnulus_apply
    (k : ℤ) {c : ℤ → ℂ} (hc : IsConvergentSeq c) (f : WeightedFourierSpace w hw.pos) (m l : ℤ) :
    (leftMulRep w hw (shiftPowAnnulus k * diagAnnulus hc) f m) l =
      c (l + (m - k)) * f (m - k) l := by
  rw [map_mul, mul_apply_eq_comp, leftMulRep_shiftPowAnnulus_apply, leftMulRep_diagAnnulus_apply]

/-- Converse part of `\label{D_formula}` (line 324): `weightedDerivOp` defines a covariant
weighted implementation whenever `AlphaCondition w' β α` holds. -/
theorem weightedDerivOp_isCovariantWeightedImpl :
    IsCovariantWeightedImpl hw hw' β hβ (weightedDerivOp w w' hw hw' β α hβ hα) where
  domain_eq := rfl
  commutator_eq a f := by
    obtain ⟨s, hconst, hs, ha_eq⟩ := laurentAnnulus_fourier_decomp a
    have ha_alg : (a : quantumAnnulusAlg) =
        ∑ k ∈ s, shiftPowAnnulus k * diagAnnulus (hconst k).isConvergentSeq := Subtype.ext <| by
      change ((a : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) = quantumAnnulusAlg.subtype
        (∑ k ∈ s, shiftPowAnnulus k * diagAnnulus (hconst k).isConvergentSeq)
      rw [map_sum]; exact ha_eq.trans (Finset.sum_congr rfl fun k _ ↦ by simp)
    have hcov_a := covDeriv_eq_sum β hβ a s hs hconst
    have hleft (g : WeightedFourierSpace w hw.pos) :
        leftMulRep w hw (a : quantumAnnulusAlg) g = ∑ k ∈ s, leftMulRep w hw
          (shiftPowAnnulus k * diagAnnulus (hconst k).isConvergentSeq) g := by
      conv_lhs => rw [ha_alg]
      rw [map_sum, sum_apply]
    have hleft' (g : WeightedFourierSpace w' hw'.pos) :
        leftMulRep w' hw' (a : quantumAnnulusAlg) g = ∑ k ∈ s, leftMulRep w' hw'
          (shiftPowAnnulus k * diagAnnulus (hconst k).isConvergentSeq) g := by
      conv_lhs => rw [ha_alg]
      rw [map_sum, sum_apply]
    ext m l; simp only [lp.coeFn_sub, Pi.sub_apply, WeightedSeqSpace.sub_apply]
    have hL : weightedDerivOp w w' hw hw' β α hβ hα
        ⟨leftMulRep w hw (a : quantumAnnulusAlg) (f : WeightedFourierSpace w hw.pos),
          leftMulRep_laurent_mem w hw a f.2⟩ m l =
        ∑ k ∈ s, (β (l + (m - 1)) * opFourierCoeff (a : L2Z →L[ℂ] L2Z) k (l + (m - 1 - k)) *
            (f : WeightedFourierSpace w hw.pos) (m - 1 - k) l -
          α l * opFourierCoeff (a : L2Z →L[ℂ] L2Z) k (l + 1 + (m - 1 - k)) *
            (f : WeightedFourierSpace w hw.pos) (m - 1 - k) (l + 1)) := by
      rw [weightedDerivOp_apply]
      change β (l + (m - 1)) * (leftMulRep w hw (a : quantumAnnulusAlg) ↑f (m - 1)) l -
        α l * (leftMulRep w hw (a : quantumAnnulusAlg) ↑f (m - 1)) (l + 1) = _
      rw [hleft ↑f]; simp only [lp.coeFn_sum, Finset.sum_apply, WeightedSeqSpace.sum_apply,
        leftMulRep_shiftPow_mul_diagAnnulus_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hR : (leftMulRep w' hw' (a : quantumAnnulusAlg)
        (weightedDerivOp w w' hw hw' β α hβ hα f) m) l =
        ∑ k ∈ s, opFourierCoeff (a : L2Z →L[ℂ] L2Z) k (l + (m - k)) *
            (β (l + (m - k - 1)) * (f : WeightedFourierSpace w hw.pos) (m - k - 1) l -
              α l * (f : WeightedFourierSpace w hw.pos) (m - k - 1) (l + 1)) := by
      rw [hleft']; simp only [lp.coeFn_sum, Finset.sum_apply, WeightedSeqSpace.sum_apply,
        leftMulRep_shiftPow_mul_diagAnnulus_apply, weightedDerivOp_apply]
    have hC : (leftMulRep w' hw' (covDeriv β hβ a : quantumAnnulusAlg)
        (weightedLaurentInclusion w w' hw hw' ⟨(f : WeightedFourierSpace w hw.pos), f.2⟩) m) l =
        ∑ k ∈ s, (β (l + (m - (k + 1)) + k) *
            opFourierCoeff (a : L2Z →L[ℂ] L2Z) k (l + (m - (k + 1))) -
          opFourierCoeff (a : L2Z →L[ℂ] L2Z) k (l + (m - (k + 1)) + 1) *
            β (l + (m - (k + 1)))) * (f : WeightedFourierSpace w hw.pos) (m - (k + 1)) l := by
      rw [hcov_a, map_sum, sum_apply]; simp only [lp.coeFn_sum, Finset.sum_apply,
        WeightedSeqSpace.sum_apply, leftMulRep_shiftPow_mul_diagAnnulus_apply,
        weightedLaurentInclusion_apply_mode]
    rw [hL, hR, hC, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [show m - 1 - k = m - (k + 1) by ring, show m - k - 1 = m - (k + 1) by ring,
      show l + (m - (k + 1)) + k = l + (m - 1) by ring,
      show l + 1 + (m - (k + 1)) = l + (m - k) by ring,
      show l + (m - (k + 1)) + 1 = l + (m - k) by ring]
    ring
  rot_covariant θ f := by
    ext m l
    rw [rotUnitary_apply, WeightedSeqSpace.smul_apply, weightedDerivOp_apply,
      lp.coeFn_smul, Pi.smul_apply, WeightedSeqSpace.smul_apply, weightedDerivOp_apply]
    rw [show (↑(⟨(rotUnitary w hw.pos θ).symm (f : WeightedFourierSpace w hw.pos),
        rotUnitary_symm_laurent_mem w hw.pos θ f.2⟩ :
          (weightedDerivOp w w' hw hw' β α hβ hα).domain) : WeightedFourierSpace w hw.pos) =
        (rotUnitary w hw.pos θ).symm ↑f from rfl,
      rotUnitary_symm, rotUnitary_apply]
    simp_rw [WeightedSeqSpace.smul_apply]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * ((-θ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination
      (β (l + (m - 1)) * (f : WeightedFourierSpace w hw.pos) (m - 1) l -
        α l * (f : WeightedFourierSpace w hw.pos) (m - 1) (l + 1)) * hexp

/-- Package `weightedDerivOp` into a `DerivationImplementation` on `quantumAnnulusAlg`. -/
noncomputable def weightedDerivOp_toImpl :
    DerivationImplementation quantumAnnulusAlg laurentAnnulusSubalg (covDeriv β hβ)
      (leftMulRep w hw) (leftMulRep w' hw') :=
  (weightedDerivOp_isCovariantWeightedImpl w w' hw hw' β α hβ hα).toDerivationImplementation

end ExplicitFormulaAndDecomp

section ExplicitCharacterization

/-- Direct proof of `\label{D_formula}` (lines 315–325): every covariant weighted implementation
`D` has the explicit form `weightedDerivOp` for a unique `α` satisfying `AlphaCondition w' β α`. -/
theorem eq_weightedDerivOp_of_isCovariantWeightedImpl
    {w w' : ℤ → ℝ} {hw : IsSummablePosWeight w} {hw' : IsSummablePosWeight w'}
    {β : ℤ → ℂ} {hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)}
    {D : WeightedFourierSpace w hw.pos →ₗ.[ℂ] WeightedFourierSpace w' hw'.pos}
    (hD : IsCovariantWeightedImpl hw hw' β hβ D) :
    ∃ (α : ℤ → ℂ) (hα : AlphaCondition w' β α), D = weightedDerivOp w w' hw hw' β α hβ hα := by
  let eOne : D.domain := ⟨annulusToWeightedFourier w hw 1,
    hD.domain_eq.ge (annulusToWeightedFourier_laurent_mem w hw 1)⟩
  let α : ℤ → ℂ := fun l ↦ β l - D eOne 1 l
  have hα : AlphaCondition w' β α := by
    rw [alphaCondition_def]
    simpa only [α, sub_sub_cancel, mul_comm] using
      (WeightedSeqSpace.hasSum_norm_sq (D eOne 1)).summable
  refine ⟨α, hα, ?_⟩
  let D₀ := weightedDerivOp w w' hw hw' β α hβ hα
  have hD₀ := weightedDerivOp_isCovariantWeightedImpl w w' hw hw' β α hβ hα
  have heOne_rot (θ : ℝ) :
      (rotUnitary w hw.pos θ).symm (eOne : WeightedFourierSpace w hw.pos) = eOne := by
    ext m l; rw [rotUnitary_symm, rotUnitary_apply, WeightedSeqSpace.smul_apply]
    change Complex.exp _ * annulusToWeightedFourier w hw 1 m l = annulusToWeightedFourier w hw 1 m l
    rw [annulusToWeightedFourier_apply_mode, OneMemClass.coe_one, one_apply_eq_self, inner_basisE]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [show l + m ≠ l by omega]
  have hDeOne_mode (m : ℤ) (hm : m ≠ 1) (l : ℤ) : D eOne m l = 0 := by
    let θ : ℝ := Real.pi / ((m - 1 : ℤ) : ℝ)
    have hcov :=
      congrArg (fun f : WeightedFourierSpace w' hw'.pos ↦ f m l) (hD.rot_covariant θ eOne)
    have hrot : (⟨(rotUnitary w hw.pos θ).symm (eOne : WeightedFourierSpace w hw.pos),
        hD.domain_eq.ge (rotUnitary_symm_laurent_mem w hw.pos θ (hD.domain_eq.le eOne.2))⟩ :
          D.domain) = eOne := Subtype.ext (heOne_rot θ)
    rw [hrot, rotUnitary_apply, WeightedSeqSpace.smul_apply, lp.coeFn_smul, Pi.smul_apply,
      WeightedSeqSpace.smul_apply] at hcov
    have hθ : ((m : ℂ) * (θ : ℂ)) = (θ : ℂ) + Real.pi := by
      have hm0 : ((m - 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hm
      have hmul : ((m - 1 : ℤ) : ℂ) * (θ : ℂ) = Real.pi := by
        simp only [θ, Complex.ofReal_div, Complex.ofReal_intCast]; exact mul_div_cancel₀ _ hm0
      calc (m : ℂ) * (θ : ℂ) = (θ : ℂ) + ((m - 1 : ℤ) : ℂ) * (θ : ℂ) := by push_cast; ring
        _ = (θ : ℂ) + Real.pi := by rw [hmul]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        -Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [mul_assoc, hθ, mul_add, Complex.exp_add, mul_comm Complex.I ↑Real.pi,
        Complex.exp_pi_mul_I]; ring
    rw [hexp] at hcov
    have h2 : (2 : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * D eOne m l) = 0 := by
      linear_combination -hcov
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))).resolve_left
      (Complex.exp_ne_zero _)
  have heOne_eq : D eOne = D₀ ⟨eOne.1, hD.domain_eq.le eOne.2⟩ := by
    ext m l; rw [weightedDerivOp_apply]
    change D eOne m l = β (l + (m - 1)) * annulusToWeightedFourier w hw 1 (m - 1) l -
      α l * annulusToWeightedFourier w hw 1 (m - 1) (l + 1)
    simp_rw [annulusToWeightedFourier_apply_mode, OneMemClass.coe_one, one_apply_eq_self,
      inner_basisE]
    by_cases hm : m = 1
    · subst hm; simp [α]
    · simp [hDeOne_mode m hm l, hm, show l + (m - 1) ≠ l by omega]
  refine LinearPMap.ext hD.domain_eq fun f hf1 hf2 ↦ ?_
  obtain ⟨b, hbf⟩ := exists_laurent_annulusToWeightedFourier w hw hf2
  have hrep : leftMulRep w hw (b : quantumAnnulusAlg)
      (eOne : WeightedFourierSpace w hw.pos) = f := by
    change leftMulRep w hw (b : quantumAnnulusAlg) (annulusToWeightedFourier w hw 1) = f
    rw [leftMulRep_annulusToWeightedFourier, mul_one, hbf]
  have h1 := hD.commutator_eq b eOne
  have h2 := hD₀.commutator_eq b ⟨eOne.1, hD.domain_eq.le eOne.2⟩
  have he1 : (⟨leftMulRep w hw (b : quantumAnnulusAlg) (eOne : WeightedFourierSpace w hw.pos),
      hD.domain_eq.ge (leftMulRep_laurent_mem w hw b (hD.domain_eq.le eOne.2))⟩ : D.domain) =
      ⟨f, hf1⟩ := Subtype.ext hrep
  have he2 : (⟨leftMulRep w hw (b : quantumAnnulusAlg) (eOne : WeightedFourierSpace w hw.pos),
      hD₀.domain_eq.ge (leftMulRep_laurent_mem w hw b (hD.domain_eq.le eOne.2))⟩ : D₀.domain) =
      ⟨f, hf2⟩ := Subtype.ext hrep
  rw [he1] at h1; rw [he2] at h2
  have hcomm_eq : D ⟨f, hf1⟩ - leftMulRep w' hw' (b : quantumAnnulusAlg) (D eOne) =
      D₀ ⟨f, hf2⟩ -
        leftMulRep w' hw' (b : quantumAnnulusAlg) (D₀ ⟨eOne.1, hD.domain_eq.le eOne.2⟩) := by
    rw [h1, h2]
  have hdiff : D ⟨f, hf1⟩ - D₀ ⟨f, hf2⟩ = leftMulRep w' hw' (b : quantumAnnulusAlg)
      (D eOne - D₀ ⟨eOne.1, hD.domain_eq.le eOne.2⟩) := by
    rw [map_sub]
    exact sub_eq_iff_eq_add.mpr (by
      rw [← sub_add_cancel (D ⟨f, hf1⟩) (leftMulRep w' hw' (b : quantumAnnulusAlg) (D eOne)),
        hcomm_eq]; abel)
  rw [heOne_eq, sub_self, map_zero, sub_eq_zero] at hdiff; exact hdiff

end ExplicitCharacterization

section CoreHelpers

private noncomputable def weightedCoordCLM (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) :
    WeightedSeqSpace w hw →L[ℂ] ℂ :=
  ({ toFun := fun u : WeightedSeqSpace w hw ↦ u l,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      WeightedSeqSpace w hw →ₗ[ℂ] ℂ).mkContinuous (√(w l))⁻¹ fun u ↦ by
    change ‖u l‖ ≤ (√(w l))⁻¹ * ‖u‖
    rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (hw l)), mul_comm]
    exact WeightedSeqSpace.norm_mul_apply_le_norm u l

private theorem weightedCoordCLM_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ)
    (u : WeightedSeqSpace w hw) : weightedCoordCLM w hw l u = u l := rfl

private noncomputable def fourierCoordCLM (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (m l : ℤ) :
    WeightedFourierSpace w hw →L[ℂ] ℂ :=
  (weightedCoordCLM w hw l).comp (lp.evalCLM ℂ (fun _ : ℤ ↦ WeightedSeqSpace w hw) 2 m)

private theorem fourierCoordCLM_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (m l : ℤ)
    (f : WeightedFourierSpace w hw) : fourierCoordCLM w hw m l f = f m l := rfl

private theorem isClosable_domRestrict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {D : E →ₗ.[ℂ] F} (hD : D.IsClosable)
    (S : Submodule ℂ E) : (D.domRestrict S).IsClosable := by
  obtain ⟨C, hC⟩ := hD
  have hsub : (D.domRestrict S).graph.topologicalClosure ≤ C.graph := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (by rw [← hC]; exact Submodule.isClosed_topologicalClosure _)
    intro p hp; obtain ⟨u, hu1, hu2⟩ := ((D.domRestrict S).mem_graph_iff).mp hp
    have hDg : p ∈ D.graph := (D.mem_graph_iff).mpr ⟨⟨u.1, u.2.2⟩, hu1,
      (LinearPMap.domRestrict_apply (y := ⟨u.1, u.2.2⟩) rfl).symm.trans hu2⟩
    rw [← hC]; exact Submodule.le_topologicalClosure _ hDg
  have hsingle : ∀ p ∈ (D.domRestrict S).graph.topologicalClosure, p.1 = 0 → p.2 = 0 := by
    intro p hp hp0; obtain ⟨v, hv1, hv2⟩ := C.mem_graph_iff.mp (hsub hp)
    have hv0 : v = 0 := Subtype.ext (hv1.trans hp0); simp [← hv2, hv0]
  exact ⟨(D.domRestrict S).graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq _ hsingle).symm⟩

private noncomputable def tentRamp (N : ℕ) (l : ℤ) : ℝ :=
  max 0 (min 1 (2 - |(l : ℝ)| / (N : ℝ)))

private theorem tentRamp_nonneg (N : ℕ) (l : ℤ) : 0 ≤ tentRamp N l := le_max_left _ _
private theorem tentRamp_le_one (N : ℕ) (l : ℤ) : tentRamp N l ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem tentRamp_eq_one_of_le (N : ℕ) (hN : 1 ≤ N) {l : ℤ} (hl : |l| ≤ (N : ℤ)) :
    tentRamp N l = 1 := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hle : |(l : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hl)
  rw [tentRamp, min_eq_left (by linarith)]; exact max_eq_right zero_le_one

private theorem tentRamp_eq_zero_of_ge (N : ℕ) (hN : 1 ≤ N) {l : ℤ}
    (hl : (2 * N : ℤ) ≤ |l|) : tentRamp N l = 0 := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hge : 2 ≤ |(l : ℝ)| / (N : ℝ) := (le_div_iff₀ hNpos).mpr (by exact_mod_cast hl)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem tentRamp_sub_le_inv (N : ℕ) (hN : 1 ≤ N) (l : ℤ) :
    |tentRamp N l - tentRamp N (l + 1)| ≤ (N : ℝ)⁻¹ := by
  have clamp_step (a b : ℝ) : max 0 (min 1 a) ≤ max 0 (min 1 b) + |a - b| := by
    refine max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) ?_
    rcases le_total 1 b with hb | hb
    · rw [min_eq_left hb]
      exact (min_le_left 1 a).trans (le_add_of_le_of_nonneg (le_max_right _ _) (abs_nonneg _))
    · rw [min_eq_right hb]
      exact (min_le_right 1 a).trans (by linarith [le_max_right 0 b, le_abs_self (a - b)])
  have hclamp (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| :=
    abs_le.mpr ⟨by linarith [clamp_step b a, abs_sub_comm b a], by linarith [clamp_step a b]⟩
  have hNpos : (0 : ℝ) < N := by positivity
  refine (hclamp _ _).trans ?_
  rw [show (2 - |(l : ℝ)| / (N : ℝ)) - (2 - |((l + 1 : ℤ) : ℝ)| / (N : ℝ)) =
      (|((l + 1 : ℤ) : ℝ)| - |(l : ℝ)|) / (N : ℝ) by ring, abs_div, abs_of_pos hNpos,
    div_le_iff₀ hNpos, inv_mul_cancel₀ hNpos.ne']
  simpa [abs_sub_comm] using abs_abs_sub_abs_le_abs_sub ((l + 1 : ℤ) : ℝ) (l : ℝ)

private noncomputable def tentCutoff (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (h : WeightedSeqSpace w hw) (N : ℕ) : WeightedSeqSpace w hw :=
  WeightedSeqSpace.ofSummable w hw (fun l ↦ (tentRamp N l : ℂ) * h l) (by
    refine (WeightedSeqSpace.hasSum_norm_sq h).summable.of_nonneg_of_le
      (fun l ↦ mul_nonneg (hw l).le (sq_nonneg _)) fun l ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentRamp_nonneg N l)]
    have hle := mul_le_of_le_one_left (norm_nonneg (h l)) (tentRamp_le_one N l)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (tentRamp_nonneg N l) (norm_nonneg _)) hle 2) (hw l).le)

private theorem tentCutoff_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (h : WeightedSeqSpace w hw) (N : ℕ) (l : ℤ) :
    tentCutoff w hw h N l = (tentRamp N l : ℂ) * h l :=
  WeightedSeqSpace.ofSummable_apply w hw _ _ l

private theorem tentCutoff_mem_c00 (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (h : WeightedSeqSpace w hw) {N : ℕ} (hN : 1 ≤ N) :
    tentCutoff w hw h N ∈ c00WeightedSubmodule w hw := by
  rw [mem_c00WeightedSubmodule_iff, isEventuallyZero_def]
  exact ⟨2 * N, fun l hl ↦ by
    rw [tentCutoff_apply, tentRamp_eq_zero_of_ge N hN (by exact_mod_cast hl), Complex.ofReal_zero,
      zero_mul]⟩

private theorem tentCutoff_tendsto (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (h : WeightedSeqSpace w hw) : Tendsto (fun N : ℕ ↦ tentCutoff w hw h N) atTop (𝓝 h) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N : ℕ ↦ ‖tentCutoff w hw h N - h‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [WeightedSeqSpace.norm_sq_eq_tsum]
    refine (tendsto_tsum_of_dominated_convergence (WeightedSeqSpace.hasSum_norm_sq h).summable
      (g := fun _ : ℤ ↦ (0 : ℝ)) (fun l ↦ ?_) (eventually_atTop.mpr ⟨1, fun N hN l ↦ ?_⟩)).trans
      (by simp)
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max 1 l.natAbs, fun N hN ↦ ?_⟩)
      dsimp only
      have h1 : |l| ≤ (N : ℤ) := by
        have := le_trans (le_max_right 1 l.natAbs) hN; cases abs_cases l <;> omega
      rw [WeightedSeqSpace.sub_apply, tentCutoff_apply,
        tentRamp_eq_one_of_le N (le_trans (le_max_left _ _) hN) h1,
        Complex.ofReal_one, one_mul, sub_self, norm_zero, sq, mul_zero, mul_zero]
    · rw [Real.norm_of_nonneg (mul_nonneg (hw l).le (sq_nonneg _)), WeightedSeqSpace.sub_apply,
        tentCutoff_apply, show (tentRamp N l : ℂ) * h l - h l =
          ((tentRamp N l - 1 : ℝ) : ℂ) * h l by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (tentRamp_le_one N l))]
      have hle : -(tentRamp N l - 1) * ‖h l‖ ≤ ‖h l‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith [tentRamp_nonneg N l])
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (by linarith [tentRamp_le_one N l]) (norm_nonneg _)) hle 2)
        (hw l).le
  simpa [Real.sqrt_zero] using Tendsto.congr (fun N ↦ Real.sqrt_sq (norm_nonneg _)) hsq.sqrt

private theorem weightedModeSingle_eq_single (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (n : ℤ)
    (h : WeightedSeqSpace w hw) :
    weightedModeSingle w hw n h = lp.single (E := fun _ ↦ WeightedSeqSpace w hw) 2 n h := by
  ext m l; simp [weightedModeSingle_apply, lp.single_apply, Pi.single_apply]

/-- Subspace of finite Laurent series with finitely supported mode entries `c₀₀(ℤ)`. -/
noncomputable def weightedLaurentC00Submodule (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    Submodule ℂ (WeightedFourierSpace w hw) where
  carrier := {f : WeightedFourierSpace w hw |
    (∃ s : Finset ℤ, ∀ n : ℤ, n ∉ s → f n = 0) ∧ ∀ n : ℤ, f n ∈ c00WeightedSubmodule w hw}
  zero_mem' := ⟨⟨∅, fun _ _ ↦ rfl⟩, fun _ ↦ (c00WeightedSubmodule w hw).zero_mem⟩
  add_mem' {f g} hf hg := by
    classical
    obtain ⟨⟨sf, hsf⟩, hcf⟩ := hf; obtain ⟨⟨sg, hsg⟩, hcg⟩ := hg
    refine ⟨⟨sf ∪ sg, fun n hn ↦ by
      simp [hsf n (hn <| Finset.mem_union_left sg ·),
        hsg n (hn <| Finset.mem_union_right sf ·)]⟩,
      fun n ↦ (c00WeightedSubmodule w hw).add_mem (hcf n) (hcg n)⟩
  smul_mem' c {f} hf := ⟨⟨hf.1.choose, fun n hn ↦ by simp [hf.1.choose_spec n hn]⟩,
    fun n ↦ (c00WeightedSubmodule w hw).smul_mem c (hf.2 n)⟩

/-- Membership characterization for `weightedLaurentC00Submodule`. -/
@[simp] theorem mem_weightedLaurentC00Submodule_iff (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (f : WeightedFourierSpace w hw) :
    f ∈ weightedLaurentC00Submodule w hw ↔
      (∃ s : Finset ℤ, ∀ n : ℤ, n ∉ s → f n = 0) ∧
        ∀ n : ℤ, f n ∈ c00WeightedSubmodule w hw := by rfl

/-- `weightedLaurentC00Submodule w hw ≤ weightedLaurentSubmodule w hw`. -/
theorem weightedLaurentC00Submodule_le_weightedLaurentSubmodule (w : ℤ → ℝ)
    (hw : ∀ l : ℤ, 0 < w l) :
    weightedLaurentC00Submodule w hw ≤ weightedLaurentSubmodule w hw := fun f hf ↦
  (mem_weightedLaurentSubmodule_iff w hw f).mpr
    ⟨hf.1, fun n ↦ ((mem_c00WeightedSubmodule_iff w hw _).mp (hf.2 n)).isEventuallyConst⟩

end CoreHelpers

section ClosabilityAndCore

variable (w w' : ℤ → ℝ) (hw : IsSummablePosWeight w) (hw' : IsSummablePosWeight w')
  (β α : ℤ → ℂ) (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
  (hα : AlphaCondition w' β α)

include w w' hw hw' β α hβ hα

omit hβ hα in
private noncomputable def modeDResidualCLM (n l : ℤ) :
    WeightedSeqSpace w hw.pos × WeightedSeqSpace w' hw'.pos →L[ℂ] ℂ :=
  (weightedCoordCLM w' hw'.pos l).comp (snd ℂ _ _) -
    (β (l + n) • (weightedCoordCLM w hw.pos l).comp (fst ℂ _ _) -
      α l • (weightedCoordCLM w hw.pos (l + 1)).comp (fst ℂ _ _))

omit hβ hα in
private theorem modeDResidualCLM_apply (n l : ℤ)
    (p : WeightedSeqSpace w hw.pos × WeightedSeqSpace w' hw'.pos) :
    modeDResidualCLM w w' hw hw' β α n l p = p.2 l - (β (l + n) * p.1 l - α l * p.1 (l + 1)) := by
  simp [modeDResidualCLM, weightedCoordCLM_apply]

/-- Each Fourier mode operator `modeD` is closable (by coordinate continuity). -/
theorem isClosable_modeD (n : ℤ) : (modeD w w' hw hw' β α hβ hα n).IsClosable := by
  let D := modeD w w' hw hw' β α hβ hα n
  have hclosed_ker (l : ℤ) :
      (D.graph.topologicalClosure : Set _) ⊆ (modeDResidualCLM w w' hw hw' β α n l) ⁻¹' {0} := by
    rw [Submodule.topologicalClosure_coe]
    refine (isClosed_singleton.preimage
      (modeDResidualCLM w w' hw hw' β α n l).continuous).closure_subset_iff.mpr fun p hp ↦ ?_
    obtain ⟨u, hu1, hu2⟩ := (D.mem_graph_iff).mp hp
    rw [Set.mem_preimage, Set.mem_singleton_iff, modeDResidualCLM_apply, ← hu2, ← hu1]
    exact sub_eq_zero.mpr (modeD_apply w w' hw hw' β α hβ hα n u l)
  have hsingle : ∀ p ∈ D.graph.topologicalClosure, p.1 = 0 → p.2 = 0 := fun p hp hp0 ↦ by
    ext l; have h0 := hclosed_ker l hp
    rw [Set.mem_preimage, Set.mem_singleton_iff, modeDResidualCLM_apply, hp0] at h0
    simpa [WeightedSeqSpace.zero_apply] using h0
  exact ⟨D.graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq D.graph.topologicalClosure hsingle).symm⟩

/-- `modeD00` is closable (as a restriction of `modeD`). -/
theorem isClosable_modeD00 (n : ℤ) : (modeD00 w w' hw hw' β α hβ hα n).IsClosable :=
  isClosable_domRestrict (isClosable_modeD w w' hw hw' β α hβ hα n) _

omit hβ hα in
private noncomputable def weightedDerivResidualCLM (m l : ℤ) :
    WeightedFourierSpace w hw.pos × WeightedFourierSpace w' hw'.pos →L[ℂ] ℂ :=
  (fourierCoordCLM w' hw'.pos m l).comp (snd ℂ _ _) -
    (β (l + (m - 1)) • (fourierCoordCLM w hw.pos (m - 1) l).comp (fst ℂ _ _) -
      α l • (fourierCoordCLM w hw.pos (m - 1) (l + 1)).comp (fst ℂ _ _))

omit hβ hα in
private theorem weightedDerivResidualCLM_apply (m l : ℤ)
    (p : WeightedFourierSpace w hw.pos × WeightedFourierSpace w' hw'.pos) :
    weightedDerivResidualCLM w w' hw hw' β α m l p =
      p.2 m l - (β (l + (m - 1)) * p.1 (m - 1) l - α l * p.1 (m - 1) (l + 1)) := by
  simp [weightedDerivResidualCLM, fourierCoordCLM_apply]

/-- The explicit covariant weighted derivation `weightedDerivOp` is closable. -/
theorem isClosable_weightedDerivOp : (weightedDerivOp w w' hw hw' β α hβ hα).IsClosable := by
  let D := weightedDerivOp w w' hw hw' β α hβ hα
  have hclosed_ker (m l : ℤ) : (D.graph.topologicalClosure : Set _) ⊆
      (weightedDerivResidualCLM w w' hw hw' β α m l) ⁻¹' {0} := by
    rw [Submodule.topologicalClosure_coe]
    refine (isClosed_singleton.preimage
      (weightedDerivResidualCLM w w' hw hw' β α m l).continuous).closure_subset_iff.mpr
        fun p hp ↦ ?_
    obtain ⟨u, hu1, hu2⟩ := (D.mem_graph_iff).mp hp
    rw [Set.mem_preimage, Set.mem_singleton_iff, weightedDerivResidualCLM_apply, ← hu2, ← hu1]
    exact sub_eq_zero.mpr (weightedDerivOp_apply w w' hw hw' β α hβ hα u m l)
  have hsingle : ∀ p ∈ D.graph.topologicalClosure, p.1 = 0 → p.2 = 0 := fun p hp hp0 ↦ by
    ext m l; have h0 := hclosed_ker m l hp
    rw [Set.mem_preimage, Set.mem_singleton_iff, weightedDerivResidualCLM_apply, hp0] at h0
    simpa using h0
  exact ⟨D.graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq D.graph.topologicalClosure hsingle).symm⟩

private theorem modeD00_tentCutoff_tendsto (n : ℤ) (h : (modeD w w' hw hw' β α hβ hα n).domain) :
    Tendsto (fun N : ℕ ↦ modeD00 w w' hw hw' β α hβ hα n
        ⟨tentCutoff w hw.pos (h : WeightedSeqSpace w hw.pos) (N + 1),
          (modeD00_domain w w' hw hw' β α hβ hα n).ge
            (tentCutoff_mem_c00 w hw.pos _ (Nat.le_add_left 1 N))⟩)
      atTop (𝓝 (modeD w w' hw hw' β α hβ hα n h)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨c₂, hc₂, hβ_le⟩ := exists_norm_derivSeq_le hβ
  obtain ⟨Ch, hCh⟩ := ((mem_modeD_domain_iff w w' hw hw' β α hβ hα n _).mp h.2).bounded
  have hCh0 : 0 ≤ Ch := (norm_nonneg _).trans (hCh 0)
  let Dh := modeD w w' hw hw' β α hβ hα n h
  let uN (N : ℕ) : (modeD00 w w' hw hw' β α hβ hα n).domain :=
    ⟨tentCutoff w hw.pos (h : WeightedSeqSpace w hw.pos) (N + 1),
      (modeD00_domain w w' hw hw' β α hβ hα n).ge
        (tentCutoff_mem_c00 w hw.pos _ (Nat.le_add_left 1 N))⟩
  let bound : ℤ → ℝ := fun l ↦
    4 * (w' l * ‖Dh l‖ ^ 2 + (w' l * (3 * c₂ * Ch) ^ 2 + Ch ^ 2 * (w' l * ‖β l - α l‖ ^ 2)))
  have hbound : Summable bound := ((WeightedSeqSpace.hasSum_norm_sq Dh).summable.add
    ((hw'.summable.mul_right _).add (hα.summable_mul_norm_sq.mul_left (Ch ^ 2)))).mul_left 4
  have hsq : Tendsto (fun N : ℕ ↦ ‖modeD00 w w' hw hw' β α hβ hα n (uN N) - Dh‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [WeightedSeqSpace.norm_sq_eq_tsum]
    refine (tendsto_tsum_of_dominated_convergence hbound (g := fun _ : ℤ ↦ (0 : ℝ))
      (fun l ↦ ?_) (Eventually.of_forall fun N l ↦ ?_)).trans (by simp)
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨l.natAbs + 1, fun N hN ↦ ?_⟩)
      dsimp only
      have h1 : |l| ≤ ((N + 1 : ℕ) : ℤ) := by cases abs_cases l <;> omega
      have h2 : |l + 1| ≤ ((N + 1 : ℕ) : ℤ) := by
        cases abs_cases (l + 1) <;> cases abs_cases l <;> omega
      rw [WeightedSeqSpace.sub_apply, modeD00_apply]; dsimp only [uN]
      rw [tentCutoff_apply, tentCutoff_apply,
        tentRamp_eq_one_of_le (N + 1) (Nat.le_add_left 1 N) h1,
        tentRamp_eq_one_of_le (N + 1) (Nat.le_add_left 1 N) h2,
        Complex.ofReal_one, one_mul, one_mul, ← modeD_apply w w' hw hw' β α hβ hα n h l,
        sub_self, norm_zero, sq, mul_zero, mul_zero]
    · rw [Real.norm_of_nonneg (mul_nonneg (hw'.pos l).le (sq_nonneg _))]
      have hsplit : (modeD00 w w' hw hw' β α hβ hα n (uN N) - Dh) l =
          ((tentRamp (N + 1) l - 1 : ℝ) : ℂ) * Dh l +
            α l * (((tentRamp (N + 1) l - tentRamp (N + 1) (l + 1) : ℝ) : ℂ) *
              (h : WeightedSeqSpace w hw.pos) (l + 1)) := by
        rw [WeightedSeqSpace.sub_apply, modeD00_apply]; dsimp only [uN]
        change β (l + n) * tentCutoff w hw.pos ↑h (N + 1) l -
          α l * tentCutoff w hw.pos ↑h (N + 1) (l + 1) - modeD w w' hw hw' β α hβ hα n h l = _
        rw [tentCutoff_apply, tentCutoff_apply, modeD_apply]; push_cast; ring
      have hbeta_ramp : ‖β l‖ * |tentRamp (N + 1) l - tentRamp (N + 1) (l + 1)| ≤ 3 * c₂ := by
        by_cases hfar : (2 * (N + 1) : ℤ) ≤ |l| ∧ (2 * (N + 1) : ℤ) ≤ |l + 1|
        · rw [tentRamp_eq_zero_of_ge (N + 1) (Nat.le_add_left 1 N) hfar.1,
            tentRamp_eq_zero_of_ge (N + 1) (Nat.le_add_left 1 N) hfar.2,
            sub_self, abs_zero, mul_zero]; positivity
        · have hl : |l| ≤ (2 * (N + 1) : ℤ) := by
            rw [not_and_or, not_le, not_le] at hfar
            cases abs_cases l <;> cases abs_cases (l + 1) <;> rcases hfar with h1 | h2 <;> omega
          have hsmall : (|l| : ℝ) + 1 ≤ 3 * ((N + 1 : ℕ) : ℝ) := by
            have : (|l| : ℝ) ≤ 2 * ((N : ℝ) + 1) := by exact_mod_cast hl
            push_cast; linarith
          have h3 := mul_le_mul (hβ_le l) (tentRamp_sub_le_inv (N + 1) (Nat.le_add_left 1 N) l)
            (abs_nonneg _) (by positivity)
          have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
          exact h3.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hc₂.le)
            (inv_nonneg.mpr hNpos.le)).trans_eq (by field_simp [hNpos.ne'])
      have hterm1 : ‖((tentRamp (N + 1) l - 1 : ℝ) : ℂ) * Dh l‖ ≤ ‖Dh l‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (tentRamp_le_one (N + 1) l))]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [tentRamp_nonneg (N + 1) l])
      have hterm2 : ‖α l * (((tentRamp (N + 1) l - tentRamp (N + 1) (l + 1) : ℝ) : ℂ) *
            (h : WeightedSeqSpace w hw.pos) (l + 1))‖ ≤ 3 * c₂ * Ch + Ch * ‖β l - α l‖ := by
        have hα_le : ‖α l‖ ≤ ‖β l‖ + ‖β l - α l‖ := by
          simpa [sub_sub_cancel] using norm_sub_le (β l) (β l - α l)
        have hdt_le : |tentRamp (N + 1) l - tentRamp (N + 1) (l + 1)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [tentRamp_nonneg (N + 1) l, tentRamp_le_one (N + 1) (l + 1)],
            by linarith [tentRamp_le_one (N + 1) l, tentRamp_nonneg (N + 1) (l + 1)]⟩
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖α l‖ * (|tentRamp (N + 1) l - tentRamp (N + 1) (l + 1)| *
              ‖(h : WeightedSeqSpace w hw.pos) (l + 1)‖)
            ≤ (‖β l‖ + ‖β l - α l‖) * (|tentRamp (N + 1) l - tentRamp (N + 1) (l + 1)| * Ch) := by
              gcongr; exact hCh (l + 1)
          _ = (‖β l‖ * |tentRamp (N + 1) l - tentRamp (N + 1) (l + 1)|) * Ch +
              Ch * (|tentRamp (N + 1) l - tentRamp (N + 1) (l + 1)| * ‖β l - α l‖) := by ring
          _ ≤ (3 * c₂) * Ch + Ch * (1 * ‖β l - α l‖) := by gcongr
          _ = 3 * c₂ * Ch + Ch * ‖β l - α l‖ := by ring
      have htri : ‖(modeD00 w w' hw hw' β α hβ hα n (uN N) - Dh) l‖ ≤
          ‖Dh l‖ + (3 * c₂ * Ch + Ch * ‖β l - α l‖) := by
        rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hnorm_sq : ‖(modeD00 w w' hw hw' β α hβ hα n (uN N) - Dh) l‖ ^ 2 ≤
          4 * (‖Dh l‖ ^ 2 + ((3 * c₂ * Ch) ^ 2 + Ch ^ 2 * ‖β l - α l‖ ^ 2)) := by
        nlinarith [sq_nonneg (‖Dh l‖ - (3 * c₂ * Ch + Ch * ‖β l - α l‖)),
          sq_nonneg (3 * c₂ * Ch - Ch * ‖β l - α l‖),
          mul_nonneg hc₂.le hCh0, norm_nonneg (Dh l), norm_nonneg (β l - α l)]
      exact (mul_le_mul_of_nonneg_left hnorm_sq (hw'.pos l).le).trans_eq (by dsimp [bound]; ring)
  simpa [Real.sqrt_zero] using Tendsto.congr (fun N ↦ Real.sqrt_sq (norm_nonneg _)) hsq.sqrt

/-- Core theorem for each Fourier mode: `\bar D_n = \bar D_{n,00}` (Prop, line 369). -/
theorem modeD00_closure_eq_modeD_closure (n : ℤ) :
    (modeD00 w w' hw hw' β α hβ hα n).closure = (modeD w w' hw hw' β α hβ hα n).closure := by
  let D := modeD w w' hw hw' β α hβ hα n
  let D00 := modeD00 w w' hw hw' β α hβ hα n
  have hcl_sub : D00.graph.topologicalClosure ≤ D.graph.topologicalClosure := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    intro p hp; obtain ⟨u, hu1, hu2⟩ := (D00.mem_graph_iff).mp hp
    exact Submodule.le_topologicalClosure _ ((D.mem_graph_iff).mpr ⟨⟨u.1, u.2.2⟩, hu1,
      (LinearPMap.domRestrict_apply (y := ⟨u.1, u.2.2⟩) rfl).symm.trans hu2⟩)
  have hcl_sup : D.graph.topologicalClosure ≤ D00.graph.topologicalClosure := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro ⟨x, y⟩ hp; obtain ⟨u, hu1, hu2⟩ := (D.mem_graph_iff).mp hp
    dsimp only at hu1 hu2; rw [← hu1, ← hu2]
    change ((u : WeightedSeqSpace w hw.pos), D u) ∈ (D00.graph.topologicalClosure : Set _)
    rw [Submodule.topologicalClosure_coe]
    have h1 := (tentCutoff_tendsto w hw.pos (u : WeightedSeqSpace w hw.pos)).comp
      (tendsto_add_atTop_nat 1)
    exact mem_closure_of_tendsto
      (h1.prodMk_nhds (modeD00_tentCutoff_tendsto w w' hw hw' β α hβ hα n u))
      (Eventually.of_forall fun N ↦ D00.mem_graph
        ⟨tentCutoff w hw.pos (u : WeightedSeqSpace w hw.pos) (N + 1),
          (modeD00_domain w w' hw hw' β α hβ hα n).ge
            (tentCutoff_mem_c00 w hw.pos _ (Nat.le_add_left 1 N))⟩)
  exact LinearPMap.eq_of_eq_graph
    ((isClosable_modeD00 w w' hw hw' β α hβ hα n).graph_closure_eq_closure_graph.symm.trans
      ((le_antisymm hcl_sub hcl_sup).trans
        (isClosable_modeD w w' hw hw' β α hβ hα n).graph_closure_eq_closure_graph))

/-- Restriction `D₀₀` of `weightedDerivOp` to finite Fourier sums of `c₀₀(ℤ)` sequences
(line 367). -/
noncomputable def weightedDerivOp00 :
    WeightedFourierSpace w hw.pos →ₗ.[ℂ] WeightedFourierSpace w' hw'.pos :=
  (weightedDerivOp w w' hw hw' β α hβ hα).domRestrict (weightedLaurentC00Submodule w hw.pos)

/-- Definitional formula for `weightedDerivOp00`. -/
theorem weightedDerivOp00_def : weightedDerivOp00 w w' hw hw' β α hβ hα =
    (weightedDerivOp w w' hw hw' β α hβ hα).domRestrict
      (weightedLaurentC00Submodule w hw.pos) := by rfl

/-- Domain of `weightedDerivOp00` equals `weightedLaurentC00Submodule w hw.pos`. -/
@[simp] theorem weightedDerivOp00_domain :
    (weightedDerivOp00 w w' hw hw' β α hβ hα).domain =
      weightedLaurentC00Submodule w hw.pos := by
  rw [weightedDerivOp00_def, LinearPMap.domRestrict_domain, weightedDerivOp_domain]
  exact inf_of_le_left (weightedLaurentC00Submodule_le_weightedLaurentSubmodule w hw.pos)

/-- `weightedDerivOp00` is closable. -/
theorem isClosable_weightedDerivOp00 : (weightedDerivOp00 w w' hw hw' β α hβ hα).IsClosable :=
  isClosable_domRestrict (isClosable_weightedDerivOp w w' hw hw' β α hβ hα) _

/-- Core theorem `\bar D = \bar D_{00}` (Proposition, lines 369–372): the closure of
`weightedDerivOp00` equals the closure of `weightedDerivOp`. -/
theorem weightedDerivOp00_closure_eq_weightedDerivOp_closure :
    (weightedDerivOp00 w w' hw hw' β α hβ hα).closure =
      (weightedDerivOp w w' hw hw' β α hβ hα).closure := by
  let D := weightedDerivOp w w' hw hw' β α hβ hα
  let D00 := weightedDerivOp00 w w' hw hw' β α hβ hα
  have hcl_sub : D00.graph.topologicalClosure ≤ D.graph.topologicalClosure := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    intro p hp; obtain ⟨u, hu1, hu2⟩ := (D00.mem_graph_iff).mp hp
    exact Submodule.le_topologicalClosure _ ((D.mem_graph_iff).mpr ⟨⟨u.1, u.2.2⟩, hu1,
      (LinearPMap.domRestrict_apply (y := ⟨u.1, u.2.2⟩) rfl).symm.trans hu2⟩)
  have hcl_sup : D.graph.topologicalClosure ≤ D00.graph.topologicalClosure := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro ⟨x, y⟩ hp; obtain ⟨u, hu1, hu2⟩ := (D.mem_graph_iff).mp hp
    dsimp only at hu1 hu2; rw [← hu1, ← hu2]
    change ((u : WeightedFourierSpace w hw.pos), D u) ∈ (D00.graph.topologicalClosure : Set _)
    rw [Submodule.topologicalClosure_coe]
    obtain ⟨s, hs⟩ := ((mem_weightedLaurentSubmodule_iff w hw.pos _).mp u.2).1
    let uN : ℕ → WeightedFourierSpace w hw.pos := fun N ↦
      ∑ n ∈ s, weightedModeSingle w hw.pos n
        (tentCutoff w hw.pos ((u : WeightedFourierSpace w hw.pos) n) (N + 1))
    have hcoord (N : ℕ) (m : ℤ) :
        uN N m = if m ∈ s then tentCutoff w hw.pos (u.1 m) (N + 1) else 0 := by
      simp only [uN, lp.coeFn_sum, Finset.sum_apply, weightedModeSingle_apply]
      exact Finset.sum_ite_eq s m fun n ↦ tentCutoff w hw.pos (u.1 n) (N + 1)
    have huN_mem (N : ℕ) : uN N ∈ D00.domain := by
      rw [weightedDerivOp00_domain, mem_weightedLaurentC00Submodule_iff]
      refine ⟨⟨s, fun m hm ↦ by simp [hcoord N m, hm]⟩, fun m ↦ ?_⟩
      rw [hcoord N m]; split_ifs with hm
      · exact tentCutoff_mem_c00 w hw.pos _ (Nat.le_add_left 1 N)
      · exact (c00WeightedSubmodule w hw.pos).zero_mem
    have huN_tendsto : Tendsto uN atTop (𝓝 (u : WeightedFourierSpace w hw.pos)) := by
      have hu_sum : (u : WeightedFourierSpace w hw.pos) =
          ∑ n ∈ s, weightedModeSingle w hw.pos n (u.1 n) := by
        ext m l; simp only [lp.coeFn_sum, Finset.sum_apply, weightedModeSingle_apply]
        change _ = (∑ n ∈ s, if m = n then u.1 n else 0) l
        rw [Finset.sum_ite_eq s m fun n ↦ u.1 n]
        by_cases hm : m ∈ s <;> [simp [hm]; simp [hm, hs m hm]]
      have hLHS : uN = fun N ↦ ∑ n ∈ s,
          lp.single (E := fun _ ↦ WeightedSeqSpace w hw.pos) 2 n
            (tentCutoff w hw.pos (u.1 n) (N + 1)) := by
        funext N; dsimp only [uN]; simp_rw [weightedModeSingle_eq_single]
      have hRHS : (u : WeightedFourierSpace w hw.pos) = ∑ n ∈ s,
          lp.single (E := fun _ ↦ WeightedSeqSpace w hw.pos) 2 n (u.1 n) := by
        simpa only [weightedModeSingle_eq_single] using hu_sum
      have hT : Tendsto (fun N ↦ ∑ n ∈ s, lp.single (E := fun _ ↦ WeightedSeqSpace w hw.pos) 2 n
          (tentCutoff w hw.pos (u.1 n) (N + 1))) atTop
          (𝓝 (∑ n ∈ s, lp.single (E := fun _ ↦ WeightedSeqSpace w hw.pos) 2 n (u.1 n))) :=
        tendsto_finsetSum s fun n _ ↦
          ((lp.isometry_single (E := fun _ ↦ WeightedSeqSpace w hw.pos) (p := 2)
            n).continuous.tendsto _).comp
            ((tentCutoff_tendsto w hw.pos (u.1 n)).comp (tendsto_add_atTop_nat 1))
      rwa [← hLHS, ← hRHS] at hT
    have hDuN_tendsto : Tendsto (fun N : ℕ ↦ D00 ⟨uN N, huN_mem N⟩) atTop (𝓝 (D u)) := by
      have hDuN_eq (N : ℕ) : D00 ⟨uN N, huN_mem N⟩ =
          ∑ n ∈ s, weightedModeSingle w' hw'.pos (n + 1)
            (modeD00 w w' hw hw' β α hβ hα n
              ⟨tentCutoff w hw.pos (u.1 n) (N + 1),
                (modeD00_domain w w' hw hw' β α hβ hα n).ge
                  (tentCutoff_mem_c00 w hw.pos _ (Nat.le_add_left 1 N))⟩) := by
        have hD_eq : D00 ⟨uN N, huN_mem N⟩ = D ⟨uN N, (huN_mem N).2⟩ :=
          LinearPMap.domRestrict_apply (y := ⟨uN N, (huN_mem N).2⟩) rfl
        rw [hD_eq, weightedDerivOp_eq_sum w w' hw hw' β α hβ hα _ s
          fun m hm ↦ by simp [hcoord N m, hm]]
        refine Finset.sum_congr rfl fun n hn ↦ congrArg _ ?_
        have hun : (uN N) n = tentCutoff w hw.pos (u.1 n) (N + 1) := by
          rw [hcoord N n, ite_eq_left_iff.mpr (absurd hn)]
        ext l; rw [modeD_apply, modeD00_apply]
        change β (l + n) * (uN N n) l - α l * (uN N n) (l + 1) = _; rw [hun]
      simp_rw [hDuN_eq]
      rw [weightedDerivOp_eq_sum w w' hw hw' β α hβ hα u s hs]
      simp_rw [weightedModeSingle_eq_single]
      exact tendsto_finsetSum s fun n _ ↦
        ((lp.isometry_single (E := fun _ ↦ WeightedSeqSpace w' hw'.pos) (p := 2)
          (n + 1)).continuous.tendsto _).comp
          (modeD00_tentCutoff_tendsto w w' hw hw' β α hβ hα n ⟨u.1 n,
            (mem_modeD_domain_iff w w' hw hw' β α hβ hα n _).mpr
              (((mem_weightedLaurentSubmodule_iff w hw.pos _).mp u.2).2 n)⟩)
    exact mem_closure_of_tendsto (huN_tendsto.prodMk_nhds hDuN_tendsto)
      (Eventually.of_forall fun N ↦ D00.mem_graph ⟨uN N, huN_mem N⟩)
  exact LinearPMap.eq_of_eq_graph
    ((isClosable_weightedDerivOp00 w w' hw hw' β α hβ hα).graph_closure_eq_closure_graph.symm.trans
      ((le_antisymm hcl_sub hcl_sup).trans
        (isClosable_weightedDerivOp w w' hw hw' β α hβ hα).graph_closure_eq_closure_graph))

omit β α hβ hα in
private noncomputable def modePairProj (n : ℤ) :
    WeightedFourierSpace w hw.pos × WeightedFourierSpace w' hw'.pos →L[ℂ]
      WeightedSeqSpace w hw.pos × WeightedSeqSpace w' hw'.pos :=
  ((lp.evalCLM ℂ (fun _ : ℤ ↦ WeightedSeqSpace w hw.pos) 2 n).comp (fst ℂ _ _)).prod
    ((lp.evalCLM ℂ (fun _ : ℤ ↦ WeightedSeqSpace w' hw'.pos) 2 (n + 1)).comp (snd ℂ _ _))

omit β α hβ hα in
private theorem modePairProj_apply (n : ℤ)
    (p : WeightedFourierSpace w hw.pos × WeightedFourierSpace w' hw'.pos) :
    modePairProj w w' hw hw' n p = (p.1 n, p.2 (n + 1)) := rfl

/-- Forward direction of the mode-wise closure characterization: every `(f, g)` in
`(weightedDerivOp ...).closure.graph` projects mode-by-mode into `(modeD ... n).closure.graph`. -/
theorem mem_modeD_closure_graph_of_mem_weightedDerivOp_closure_graph
    {p : WeightedFourierSpace w hw.pos × WeightedFourierSpace w' hw'.pos}
    (hp : p ∈ (weightedDerivOp w w' hw hw' β α hβ hα).closure.graph) (n : ℤ) :
    (p.1 n, p.2 (n + 1)) ∈ (modeD w w' hw hw' β α hβ hα n).closure.graph := by
  let D := weightedDerivOp w w' hw hw' β α hβ hα
  let Dn := modeD w w' hw hw' β α hβ hα n
  have hsub : (D.graph : Set _) ⊆ modePairProj w w' hw hw' n ⁻¹' (Dn.closure.graph : Set _) := by
    intro q hq; obtain ⟨u, hu1, hu2⟩ := (D.mem_graph_iff).mp hq
    rw [Set.mem_preimage, SetLike.mem_coe, modePairProj_apply, ← hu1, ← hu2,
      weightedDerivOp_apply_mode,
      ← (isClosable_modeD w w' hw hw' β α hβ hα n).graph_closure_eq_closure_graph]
    exact Submodule.le_topologicalClosure _ (Dn.mem_graph ⟨u.1 n, _⟩)
  have hclosed : _root_.IsClosed (modePairProj w w' hw hw' n ⁻¹' (Dn.closure.graph : Set _)) :=
    (isClosable_modeD w w' hw hw' β α hβ hα n).closure_isClosed.preimage
      (modePairProj w w' hw hw' n).continuous
  have hclos : (D.closure.graph : Set _) ⊆
      modePairProj w w' hw hw' n ⁻¹' (Dn.closure.graph : Set _) := by
    rw [← (isClosable_weightedDerivOp w w' hw hw' β α hβ hα).graph_closure_eq_closure_graph,
      Submodule.topologicalClosure_coe]
    exact closure_minimal hsub hclosed
  exact hclos hp

/-- Every `f` in `(weightedDerivOp ...).closure.domain` has every mode `f n` in
`(modeD ... n).closure.domain`. -/
theorem weightedDerivOp_closure_mem_modeD_closure {f : WeightedFourierSpace w hw.pos}
    (hf : f ∈ (weightedDerivOp w w' hw hw' β α hβ hα).closure.domain) (n : ℤ) :
    f n ∈ (modeD w w' hw hw' β α hβ hα n).closure.domain :=
  (modeD w w' hw hw' β α hβ hα n).closure.mem_domain_of_mem_graph
    (mem_modeD_closure_graph_of_mem_weightedDerivOp_closure_graph w w' hw hw' β α hβ hα
      ((weightedDerivOp w w' hw hw' β α hβ hα).closure.mem_graph ⟨f, hf⟩) n)

/-- Mode-wise action of `(weightedDerivOp ...).closure` (Proposition, lines 369–372):
`(D.closure f) (n + 1) = (D_n).closure (f n)`. -/
theorem modeD_closure_apply_mode (f : (weightedDerivOp w w' hw hw' β α hβ hα).closure.domain)
    (n : ℤ) (hfn : (f : WeightedFourierSpace w hw.pos) n ∈
      (modeD w w' hw hw' β α hβ hα n).closure.domain :=
      weightedDerivOp_closure_mem_modeD_closure w w' hw hw' β α hβ hα f.2 n) :
    (weightedDerivOp w w' hw hw' β α hβ hα).closure f (n + 1) =
      (modeD w w' hw hw' β α hβ hα n).closure ⟨(f : WeightedFourierSpace w hw.pos) n, hfn⟩ :=
  ((modeD w w' hw hw' β α hβ hα n).closure.image_iff hfn).mpr
    (mem_modeD_closure_graph_of_mem_weightedDerivOp_closure_graph w w' hw hw' β α hβ hα
      ((weightedDerivOp w w' hw hw' β α hβ hα).closure.mem_graph f) n)

/-- Complete mode-wise characterization of `(weightedDerivOp ...).closure.domain`:
`f ∈ dom(\bar D)` iff `f n ∈ dom(\bar D_n)` for all `n` and `n ↦ \bar D_n(f n)` lies in `ℓ²(ℤ)`. -/
theorem mem_weightedDerivOp_closure_domain_iff (f : WeightedFourierSpace w hw.pos) :
    f ∈ (weightedDerivOp w w' hw hw' β α hβ hα).closure.domain ↔
      ∃ hf : ∀ n : ℤ, f n ∈ (modeD w w' hw hw' β α hβ hα n).closure.domain,
        Memℓp (fun n : ℤ ↦ (modeD w w' hw hw' β α hβ hα n).closure ⟨f n, hf n⟩) 2 := by
  let D := weightedDerivOp w w' hw hw' β α hβ hα
  constructor
  · intro hf
    have hfn := weightedDerivOp_closure_mem_modeD_closure w w' hw hw' β α hβ hα hf
    refine ⟨hfn, ?_⟩
    have heq : (fun n : ℤ ↦ (modeD w w' hw hw' β α hβ hα n).closure ⟨f n, hfn n⟩) =
        fun n : ℤ ↦ D.closure ⟨f, hf⟩ (n + 1) :=
      funext fun n ↦ (modeD_closure_apply_mode w w' hw hw' β α hβ hα ⟨f, hf⟩ n (hfn n)).symm
    rw [heq]
    exact memℓp_gen <| (Equiv.addRight (1 : ℤ)).summable_iff.mpr <|
      (lp.memℓp (D.closure ⟨f, hf⟩)).summable (by norm_num)
  · rintro ⟨hfn, hmem⟩
    let gseq : ℤ → WeightedSeqSpace w' hw'.pos := fun m ↦
      (modeD w w' hw hw' β α hβ hα (m - 1)).closure ⟨f (m - 1), hfn (m - 1)⟩
    have hid {a b : ℤ} (h : a = b) (ha : f a ∈ (modeD w w' hw hw' β α hβ hα a).closure.domain)
        (hb : f b ∈ (modeD w w' hw hw' β α hβ hα b).closure.domain) :
        (modeD w w' hw hw' β α hβ hα a).closure ⟨f a, ha⟩ =
          (modeD w w' hw hw' β α hβ hα b).closure ⟨f b, hb⟩ := by subst h; rfl
    have hg_mem : Memℓp gseq 2 := memℓp_gen <|
      ((Equiv.addRight (-1 : ℤ)).summable_iff.mpr (hmem.summable (by norm_num))).congr
        fun m ↦ by dsimp [gseq]; rw [hid (sub_eq_add_neg m 1).symm]
    let g : WeightedFourierSpace w' hw'.pos := ⟨gseq, hg_mem⟩
    have hgraph : (f, g) ∈ D.closure.graph := by
      rw [← (isClosable_weightedDerivOp w w' hw hw' β α hβ hα).graph_closure_eq_closure_graph,
        ← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨sf, hsf⟩ := eventually_atTop.mp
        ((Metric.tendsto_nhds.mp (lp.hasSum_single ENNReal.ofNat_ne_top f)) (ε / 4) (by positivity))
      obtain ⟨sg, hsg⟩ := eventually_atTop.mp
        ((Metric.tendsto_nhds.mp (lp.hasSum_single ENNReal.ofNat_ne_top g)) (ε / 4) (by positivity))
      let s : Finset ℤ := sf ∪ sg.image (· - 1)
      let t : Finset ℤ := s.image (· + 1)
      have hs_sub : sf ⊆ s := Finset.subset_union_left
      have ht_sub : sg ⊆ t := fun m hm ↦ Finset.mem_image.mpr
        ⟨m - 1, Finset.mem_union_right sf (Finset.mem_image_of_mem _ hm), sub_add_cancel m 1⟩
      let δ : ℝ := ε / (4 * ((s.card : ℝ) + 1))
      have hδ : 0 < δ := by positivity
      have hex (n : ℤ) : ∃ v : (modeD w w' hw hw' β α hβ hα n).domain,
          dist ((v : WeightedSeqSpace w hw.pos), modeD w w' hw hw' β α hβ hα n v)
            (f n, g (n + 1)) < δ := by
        have hgm : g (n + 1) = (modeD w w' hw hw' β α hβ hα n).closure ⟨f n, hfn n⟩ := by
          change gseq (n + 1) = _; exact hid (add_sub_cancel_right n 1) _ _
        have hp : (f n, g (n + 1)) ∈ (modeD w w' hw hw' β α hβ hα n).graph.topologicalClosure := by
          rw [(isClosable_modeD w w' hw hw' β α hβ hα n).graph_closure_eq_closure_graph, hgm]
          exact (modeD w w' hw hw' β α hβ hα n).closure.mem_graph ⟨f n, hfn n⟩
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hp
        obtain ⟨q, hq_mem, hq_dist⟩ := hp δ hδ
        obtain ⟨v, hv1, hv2⟩ := (modeD w w' hw hw' β α hβ hα n).mem_graph_iff.mp hq_mem
        have hq_eq : ((v : WeightedSeqSpace w hw.pos), modeD w w' hw hw' β α hβ hα n v) = q :=
          Prod.ext hv1 hv2
        exact ⟨v, by rw [hq_eq, dist_comm]; exact hq_dist⟩
      choose v hv using hex
      let u_val : WeightedFourierSpace w hw.pos :=
        ∑ n ∈ s, weightedModeSingle w hw.pos n (v n : WeightedSeqSpace w hw.pos)
      have hu_coord (m : ℤ) : u_val m = if m ∈ s then (v m : WeightedSeqSpace w hw.pos) else 0 := by
        simp only [u_val, lp.coeFn_sum, Finset.sum_apply, weightedModeSingle_apply]
        exact Finset.sum_ite_eq s m fun n ↦ (v n : WeightedSeqSpace w hw.pos)
      have hu_mem : u_val ∈ D.domain := (mem_weightedLaurentSubmodule_iff w hw.pos u_val).mpr
        ⟨⟨s, fun m hm ↦ by simp [hu_coord m, hm]⟩, fun m ↦ by
          rw [hu_coord m]; split_ifs with hm
          · exact (mem_modeD_domain_iff w w' hw hw' β α hβ hα m _).mp (v m).2
          · exact isEventuallyConst_const 0⟩
      let u : D.domain := ⟨u_val, hu_mem⟩
      have hDu : D u = ∑ n ∈ s, weightedModeSingle w' hw'.pos (n + 1)
          (modeD w w' hw hw' β α hβ hα n (v n)) := by
        rw [weightedDerivOp_eq_sum w w' hw hw' β α hβ hα u s fun m hm ↦ by
          change u_val m = 0; simp [hu_coord m, hm]]
        refine Finset.sum_congr rfl fun n hn ↦ congrArg _ ?_
        have hun : u_val n = (v n : WeightedSeqSpace w hw.pos) := by
          rw [hu_coord n, ite_eq_left_iff.mpr (absurd hn)]
        ext l; rw [modeD_apply, modeD_apply]
        change β (l + n) * u_val n l - α l * u_val n (l + 1) = _; rw [hun]
      have hg_sum : ∑ m ∈ t, lp.single (E := fun _ ↦ WeightedSeqSpace w' hw'.pos) 2 m (g m) =
          ∑ n ∈ s, weightedModeSingle w' hw'.pos (n + 1) (g (n + 1)) := by
        rw [Finset.sum_image fun a _ b _ h ↦ add_right_cancel h]
        exact Finset.sum_congr rfl fun n _ ↦
          (weightedModeSingle_eq_single w' hw'.pos (n + 1) _).symm
      have hs_mul_δ : (s.card : ℝ) * δ < ε / 4 := by
        have hmul : (s.card : ℝ) * δ = (s.card : ℝ) * ε / (4 * ((s.card : ℝ) + 1)) := by
          dsimp [δ]; ring
        rw [hmul, div_lt_iff₀ (by positivity)]; linarith
      have hdist_u : dist u_val f < ε / 2 := by
        refine (dist_triangle u_val (∑ n ∈ s, weightedModeSingle w hw.pos n (f n)) f).trans_lt ?_
        have h1 : dist u_val (∑ n ∈ s, weightedModeSingle w hw.pos n (f n)) < ε / 4 := by
          rw [dist_eq_norm, ← Finset.sum_sub_distrib]
          have hle : ∑ n ∈ s, ‖weightedModeSingle w hw.pos n (v n : WeightedSeqSpace w hw.pos) -
              weightedModeSingle w hw.pos n (f n)‖ ≤ ∑ _ ∈ s, δ :=
            Finset.sum_le_sum fun n _ ↦ by
              rw [weightedModeSingle_eq_single, weightedModeSingle_eq_single, ← dist_eq_norm,
                (lp.isometry_single (E := fun _ ↦ WeightedSeqSpace w hw.pos)
                  (p := 2) n).dist_eq]
              exact ((le_max_left _ _).trans_lt (hv n)).le
          refine (norm_sum_le _ _).trans_lt (hle.trans_lt ?_)
          simpa only [Finset.sum_const, nsmul_eq_mul] using hs_mul_δ
        have h2 : dist (∑ n ∈ s, weightedModeSingle w hw.pos n (f n)) f < ε / 4 := by
          simp_rw [weightedModeSingle_eq_single]; exact hsf s hs_sub
        linarith
      have hdist_Du : dist (D u) g < ε / 2 := by
        refine (dist_triangle (D u)
          (∑ n ∈ s, weightedModeSingle w' hw'.pos (n + 1) (g (n + 1))) g).trans_lt ?_
        have h1 :
            dist (D u) (∑ n ∈ s, weightedModeSingle w' hw'.pos (n + 1) (g (n + 1))) < ε / 4 := by
          rw [hDu, dist_eq_norm, ← Finset.sum_sub_distrib]
          have hle : ∑ n ∈ s, ‖weightedModeSingle w' hw'.pos (n + 1)
              (modeD w w' hw hw' β α hβ hα n (v n)) -
              weightedModeSingle w' hw'.pos (n + 1) (g (n + 1))‖ ≤ ∑ _ ∈ s, δ :=
            Finset.sum_le_sum fun n _ ↦ by
              rw [weightedModeSingle_eq_single, weightedModeSingle_eq_single, ← dist_eq_norm,
                (lp.isometry_single (E := fun _ ↦ WeightedSeqSpace w' hw'.pos)
                  (p := 2) (n + 1)).dist_eq]
              exact ((le_max_right _ _).trans_lt (hv n)).le
          refine (norm_sum_le _ _).trans_lt (hle.trans_lt ?_)
          simpa only [Finset.sum_const, nsmul_eq_mul] using hs_mul_δ
        have h2 : dist (∑ n ∈ s, weightedModeSingle w' hw'.pos (n + 1) (g (n + 1))) g < ε / 4 := by
          rw [← hg_sum]; exact hsg t ht_sub
        linarith
      refine ⟨(u.1, D u), D.mem_graph u, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(dist_comm f u_val ▸ hdist_u).trans (half_lt_self hε),
        (dist_comm g (D u) ▸ hdist_Du).trans (half_lt_self hε)⟩
    exact D.closure.mem_domain_of_mem_graph hgraph

end ClosabilityAndCore

end Papers.arxiv_2301_08655
