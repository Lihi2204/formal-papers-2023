module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17186.PuiseuxAsymptotics
public import Papers.arxiv_2311_17186.SymmetricJetGenericity

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finsupp.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Implicit Function Theorem Auxiliary Branches and Universal $O(\lambda^{\bar{p}})$ Bound

Formalizes the Implicit Function Theorem continuation of auxiliary steady states, grid-series
regularity of `Hypernetwork.auxImplicitBranch`, the iterative Puiseux truncation step, the
universal $O(\lambda^{\bar{p}})$ reluctant difference bound, and
the universal lower bound `genericComponentOrder xS` on auxiliary branch exponents from Section 4 of
Sören von der Gracht, Eddie Nijholt, and Bob Rink, *Higher order interactions lead to "reluctant"
synchrony breaking* (`arXiv:2311.17186v2`), under standard Lean axioms.

## Main declarations

- **Implicit Function Theorem continuation of auxiliary steady states**:
  `Hypernetwork.exists_auxImplicitSolution`, `Hypernetwork.auxImplicitMap`,
  `Hypernetwork.auxImplicitBranch`, `Hypernetwork.sliceCoord`,
  `Hypernetwork.tendsto_auxImplicitBranch_zero`,
  `Hypernetwork.eventually_augAux_eq_zero_auxImplicitBranch`,
  `Hypernetwork.eventually_eq_auxImplicitBranch_of_eq_zero`.
- **Universal $O(\lambda^{\bar{p}})$ bound and iterative Puiseux truncation**:
  `Hypernetwork.exists_closedGrid_rMin_and_jetOrder`,
  `Hypernetwork.hasGridExpansion_auxImplicitBranch`, `Hypernetwork.auxBranch_eq_isBigO`,
  `Hypernetwork.truncReplacement_isBigO`,
  `Hypernetwork.truncLe_auxImplicitBranch_eq_of_truncLt_eq`,
  `Hypernetwork.truncLe_auxImplicitBranch_eq_of_lt`,
  `Hypernetwork.auxImplicitBranch_sub_isBigO_asynchronyOrder`,
  `Hypernetwork.minCompOrder_grid_props`, `Hypernetwork.genericComponentOrder_mem_closedGrid`,
  `Hypernetwork.gridCoeff_auxImplicitBranch_eq_zero_of_lt_genericComponentOrder`.

## Source correspondence

- Proof of Theorem `\label{mainbifurcation}` (`\label{eq:iterativesolve}` through
  `\label{eq:toshowdiffpowersyy}`, `main.tex` lines 651–715):
  `Hypernetwork.exists_auxImplicitSolution`, `Hypernetwork.auxImplicitBranch`,
  `Hypernetwork.hasGridExpansion_auxImplicitBranch`,
  `Hypernetwork.truncLe_auxImplicitBranch_eq_of_truncLt_eq`,
  `Hypernetwork.truncLe_auxImplicitBranch_eq_of_lt`,
  `Hypernetwork.auxImplicitBranch_sub_isBigO_asynchronyOrder`,
  `Hypernetwork.gridCoeff_auxImplicitBranch_eq_zero_of_lt_genericComponentOrder`.

## Formalization Notes

None.
-/

public section

open Filter Finset Asymptotics
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### 1. Implicit Function Theorem Continuation of Auxiliary Steady States -/

section AuxImplicitContinuation

private lemma tendsto_rpow_nhdsGT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_pos_nhdsGT : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), 0 < lam :=
  eventually_mem_nhdsWithin

private lemma isLittleO_rpow_gt {p q : ℝ} (hpq : p < q) :
    (fun lam : ℝ ↦ lam ^ q) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  isLittleO_of_tendsto'
    (eventually_pos_nhdsGT.mono fun _ hlam h0 ↦ absurd h0 (Real.rpow_pos_of_pos hlam p).ne')
    ((tendsto_rpow_nhdsGT (sub_pos.mpr hpq)).congr' <|
      eventually_pos_nhdsGT.mono fun _ hlam ↦ Real.rpow_sub hlam q p)

private lemma isBigO_rpow_ge {p q : ℝ} (hpq : p ≤ q) :
    (fun lam : ℝ ↦ lam ^ q) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  hpq.eq_or_lt.elim (fun h ↦ h ▸ isBigO_refl _ _) fun hlt ↦ (isLittleO_rpow_gt hlt).isBigO

/-- Local $C^\infty$ Implicit Function Theorem continuation for an admissible auxiliary response
`F(Y, X, lam)` with `deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0`: produces a local $C^\infty$ solution map
`Ψ : ((EvenPerm (k + 1) → Fin k → ℝ) × ℝ) → ℝ` with `Ψ (0, 0) = 0`, local existence and uniqueness
on open neighborhoods of `0` and `(0, 0)`, and local half-permutation invariance. -/
theorem exists_auxImplicitSolution {k : ℕ}
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0) :
    ∃ Ψ : ((EvenPerm (k + 1) → Fin k → ℝ) × ℝ) → ℝ,
      Ψ (0, 0) = 0 ∧ ContDiffAt ℝ ∞ Ψ (0, 0) ∧
      (∃ U_Y ∈ 𝓝 (0 : ℝ),
        ∃ U_W ∈ 𝓝 ((0 : EvenPerm (k + 1) → Fin k → ℝ), (0 : ℝ)),
          (∀ w ∈ U_W, Ψ w ∈ U_Y ∧ F (Ψ w, w) = 0) ∧
          (∀ y ∈ U_Y, ∀ w ∈ U_W, F (y, w) = 0 → y = Ψ w)) ∧
      (∀ π : Equiv.Perm (EvenPerm (k + 1)),
        ∀ᶠ w : (EvenPerm (k + 1) → Fin k → ℝ) × ℝ in 𝓝 (0, 0),
          Ψ (w.1 ∘ π, w.2) = Ψ w) := by
  rw [isAdmissibleAuxResponse_iff] at hF
  let W := (EvenPerm (k + 1) → Fin k → ℝ) × ℝ
  let a : ℝ := deriv (fun Y ↦ F (Y, 0, 0)) 0
  have hF_diff : DifferentiableAt ℝ F (0, (0 : W)) :=
    (hF.1.contDiffAt.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero
  let L : (ℝ × W) →L[ℝ] ℝ := fderiv ℝ F (0, (0 : W))
  have hL_y : L (1, 0) = a := by
    have hin : HasDerivAt (fun Y : ℝ ↦ (Y, (0 : W))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : W))
    exact (hF_diff.hasFDerivAt.comp_hasDerivAt 0 hin).deriv.symm
  have hL_split : ∀ (u : ℝ) (w : W), L (u, w) = a * u + L (0, w) := fun u w ↦ by
    have hdecomp : (u, w) = u • ((1 : ℝ), (0 : W)) + ((0 : ℝ), w) :=
      Prod.ext (by simp) (by simp)
    rw [hdecomp, map_add, map_smul, hL_y, smul_eq_mul, mul_comm]
  let F_map : ℝ × W → ℝ × W := fun p ↦ (F p, p.2)
  have hF_map_sm : ContDiffAt ℝ ∞ F_map (0, (0 : W)) :=
    hF.1.contDiffAt.prodMk contDiffAt_snd
  let E_tot : (ℝ × W) ≃L[ℝ] (ℝ × W) :=
    { toFun := fun p ↦ (L p, p.2)
      map_add' := fun p q ↦ Prod.ext (map_add L p q) rfl
      map_smul' := fun r p ↦ Prod.ext (map_smul L r p) rfl
      invFun := fun q ↦ ((q.1 - L (0, q.2)) / a, q.2)
      left_inv := fun ⟨u, w⟩ ↦ Prod.ext
        (by dsimp; rw [hL_split, add_sub_cancel_right, mul_div_cancel_left₀ u ha]) rfl
      right_inv := fun ⟨v, w⟩ ↦ Prod.ext
        (by dsimp; rw [hL_split, mul_div_cancel₀ _ ha, sub_add_cancel]) rfl
      continuous_toFun := L.continuous.prodMk continuous_snd
      continuous_invFun := ((continuous_fst.sub
        (L.continuous.comp (continuous_const.prodMk continuous_snd))).div_const a).prodMk
        continuous_snd }
  have hF_fd : HasFDerivAt F_map (E_tot : ℝ × W →L[ℝ] ℝ × W) (0, (0 : W)) :=
    hF_diff.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ W).hasFDerivAt
  have hne_top : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let φ := hF_map_sm.toOpenPartialHomeomorph F_map hF_fd hne_top
  let locInv := hF_map_sm.localInverse hF_fd hne_top
  let Ψ : W → ℝ := fun w ↦ (locInv (0, w)).1
  have h0_img : F_map (0, (0 : W)) = (0, (0 : W)) := Prod.ext hF.2.1 rfl
  have hΨ0 : Ψ (0, 0) = 0 := by
    have h := congr_arg Prod.fst (hF_map_sm.localInverse_apply_image hF_fd hne_top)
    change (locInv (F_map (0, (0 : W)))).1 = 0 at h
    rwa [h0_img] at h
  have hinv_sm : ContDiffAt ℝ ∞ locInv (0, (0 : W)) := by
    have h := hF_map_sm.to_localInverse hF_fd hne_top
    change ContDiffAt ℝ ∞ locInv (F_map (0, (0 : W))) at h
    rwa [h0_img] at h
  have hΨ_sm : ContDiffAt ℝ ∞ Ψ (0, 0) :=
    contDiffAt_fst.comp ((0 : EvenPerm (k + 1) → Fin k → ℝ), (0 : ℝ))
      (hinv_sm.comp (0, 0) (contDiffAt_const.prodMk contDiffAt_id))
  have hsrc_nhds : φ.source ∈ 𝓝 ((0 : ℝ), (0 : W)) :=
    φ.open_source.mem_nhds (hF_map_sm.mem_toOpenPartialHomeomorph_source hF_fd hne_top)
  obtain ⟨U_Y, hUY_nhds, U_W0, hUW0_nhds, hprod_sub⟩ := mem_nhds_prod_iff.mp hsrc_nhds
  have htgt_nhds : {w : W | ((0 : ℝ), w) ∈ φ.target} ∈ 𝓝 (0 : W) := by
    have hmem_tgt : ((0 : ℝ), (0 : W)) ∈ φ.target := by
      have h := hF_map_sm.image_mem_toOpenPartialHomeomorph_target hF_fd hne_top
      rwa [h0_img] at h
    exact (continuousAt_const.prodMk continuousAt_id).eventually (φ.open_target.mem_nhds hmem_tgt)
  have hΨ_pre : Ψ ⁻¹' U_Y ∈ 𝓝 (0 : W) :=
    hΨ_sm.continuousAt.preimage_mem_nhds (by simpa [hΨ0] using hUY_nhds)
  let U_W : Set W := U_W0 ∩ {w : W | ((0 : ℝ), w) ∈ φ.target} ∩ (Ψ ⁻¹' U_Y)
  have hUW_nhds : U_W ∈ 𝓝 (0, 0) :=
    Filter.inter_mem (Filter.inter_mem hUW0_nhds htgt_nhds) hΨ_pre
  have hex_uniq : (∀ w ∈ U_W, Ψ w ∈ U_Y ∧ F (Ψ w, w) = 0) ∧
      (∀ y ∈ U_Y, ∀ w ∈ U_W, F (y, w) = 0 → y = Ψ w) := by
    refine ⟨fun w hw ↦ ⟨hw.2, ?_⟩, fun y hy w hw hFyw ↦ ?_⟩
    · have hright : F_map (φ.symm (0, w)) = (0, w) := φ.right_inv hw.1.2
      have h2 : (φ.symm (0, w)).2 = w := congr_arg Prod.snd hright
      have h1 : F (φ.symm (0, w)) = 0 := congr_arg Prod.fst hright
      change F ((φ.symm (0, w)).1, w) = 0
      rwa [← Prod.eta (φ.symm (0, w)), h2] at h1
    · have hsrc : (y, w) ∈ φ.source := hprod_sub ⟨hy, hw.1.1⟩
      have hleft : φ.symm (F_map (y, w)) = (y, w) := φ.left_inv hsrc
      have hF_eq : F_map (y, w) = (0, w) := Prod.ext hFyw rfl
      rw [hF_eq] at hleft
      exact (congr_arg Prod.fst hleft).symm
  refine ⟨Ψ, hΨ0, hΨ_sm, ⟨U_Y, hUY_nhds, U_W, hUW_nhds, hex_uniq⟩, fun π ↦ ?_⟩
  have hperm_cont : Continuous (fun w : W ↦ (w.1 ∘ π, w.2)) :=
    (continuous_pi fun σ ↦ continuous_pi fun r ↦
      (continuous_apply r).comp ((continuous_apply (π σ)).comp continuous_fst)).prodMk
      continuous_snd
  have hperm_nhds : (fun w : W ↦ (w.1 ∘ π, w.2)) ⁻¹' U_W ∈ 𝓝 (0, 0) := by
    have h0_perm : ((0 : EvenPerm (k + 1) → Fin k → ℝ) ∘ π, (0 : ℝ)) = (0, 0) :=
      Prod.ext rfl rfl
    exact hperm_cont.continuousAt.preimage_mem_nhds (by rwa [h0_perm])
  filter_upwards [hUW_nhds, hperm_nhds] with w hw hw_perm
  have hsol_w := hex_uniq.1 w hw
  have hF_perm : F (Ψ w, w.1 ∘ π, w.2) = 0 := by
    rw [isHalfPermInvariant_iff.mp (hF.2.2 (Ψ w) w.2) π w.1]; exact hsol_w.2
  exact (hex_uniq.2 (Ψ w) hsol_w.1 (w.1 ∘ π, w.2) hw_perm hF_perm).symm

/-- Canonical local implicit solution map `Ψ(X, lam)` for `F` when `F` is admissible and
`deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0` (`0` otherwise). -/
noncomputable def auxImplicitMap (k : ℕ)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) :
    ((EvenPerm (k + 1) → Fin k → ℝ) × ℝ) → ℝ := by
  classical
  exact if h : IsAdmissibleAuxResponse k F ∧ deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 then
    Classical.choose (exists_auxImplicitSolution h.1 h.2)
  else 0

theorem auxImplicitMap_def (k : ℕ)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) :
    auxImplicitMap k F = by
      classical
      exact if h : IsAdmissibleAuxResponse k F ∧ deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 then
        Classical.choose (exists_auxImplicitSolution h.1 h.2)
      else 0 := by rfl

private lemma auxImplicitMap_spec {k : ℕ}
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0) :
    auxImplicitMap k F (0, 0) = 0 ∧
    ContDiffAt ℝ ∞ (auxImplicitMap k F) (0, 0) ∧
    (∃ U_Y ∈ 𝓝 (0 : ℝ),
      ∃ U_W ∈ 𝓝 ((0 : EvenPerm (k + 1) → Fin k → ℝ), (0 : ℝ)),
        (∀ w ∈ U_W, auxImplicitMap k F w ∈ U_Y ∧ F (auxImplicitMap k F w, w) = 0) ∧
        (∀ y ∈ U_Y, ∀ w ∈ U_W, F (y, w) = 0 → y = auxImplicitMap k F w)) ∧
    (∀ π : Equiv.Perm (EvenPerm (k + 1)),
      ∀ᶠ w : (EvenPerm (k + 1) → Fin k → ℝ) × ℝ in 𝓝 (0, 0),
        auxImplicitMap k F (w.1 ∘ π, w.2) = auxImplicitMap k F w) := by
  classical
  have hcond : IsAdmissibleAuxResponse k F ∧ deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0 := ⟨hF, ha⟩
  have heq : auxImplicitMap k F = Classical.choose (exists_auxImplicitSolution hF ha) := by
    rw [auxImplicitMap_def, dite_eq_left hcond]
  rw [heq]
  exact Classical.choose_spec (exists_auxImplicitSolution hF ha)

private lemma fin2_eq_zero_or_one : ∀ s : Fin 2, s = 0 ∨ s = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Canonical auxiliary steady-state branch `(y_0(lam), y_1(lam))` along a core curve
`xS : ℝ → Fin (k + 1) → ℝ`, evaluating `auxImplicitMap k F` on `evenSlice (xS lam)` and
`oddSlice (xS lam) ∘ oddPermEquiv hk`. -/
noncomputable def auxImplicitBranch {k : ℕ} (hk : 1 ≤ k)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ)
    (xS : ℝ → Fin (k + 1) → ℝ) (lam : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => auxImplicitMap k F (evenSlice (xS lam), lam)
  | ⟨1, _⟩ => auxImplicitMap k F (oddSlice (xS lam) ∘ oddPermEquiv hk, lam)

@[simp]
theorem auxImplicitBranch_zero {k : ℕ} (hk : 1 ≤ k)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ)
    (xS : ℝ → Fin (k + 1) → ℝ) (lam : ℝ) :
    auxImplicitBranch hk F xS lam 0 = auxImplicitMap k F (evenSlice (xS lam), lam) := by rfl

@[simp]
theorem auxImplicitBranch_one {k : ℕ} (hk : 1 ≤ k)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ)
    (xS : ℝ → Fin (k + 1) → ℝ) (lam : ℝ) :
    auxImplicitBranch hk F xS lam 1 =
      auxImplicitMap k F (oddSlice (xS lam) ∘ oddPermEquiv hk, lam) := by rfl

/-- Parity-indexed slice coordinate `evenSlice (xS lam)` (`s = 0`) or
`oddSlice (xS lam) ∘ oddPermEquiv hk` (`s = 1`). -/
def sliceCoord {k : ℕ} (hk : 1 ≤ k) (xS : ℝ → Fin (k + 1) → ℝ)
    (s : Fin 2) (lam : ℝ) : EvenPerm (k + 1) → Fin k → ℝ :=
  if s = 0 then evenSlice (xS lam) else oddSlice (xS lam) ∘ oddPermEquiv hk

theorem sliceCoord_def {k : ℕ} (hk : 1 ≤ k) (xS : ℝ → Fin (k + 1) → ℝ)
    (s : Fin 2) (lam : ℝ) :
    sliceCoord hk xS s lam =
      if s = 0 then evenSlice (xS lam) else oddSlice (xS lam) ∘ oddPermEquiv hk := by rfl

@[simp] theorem sliceCoord_zero {k : ℕ} (hk : 1 ≤ k) (xS : ℝ → Fin (k + 1) → ℝ) (lam : ℝ) :
    sliceCoord hk xS 0 lam = evenSlice (xS lam) := by rfl

@[simp] theorem sliceCoord_one {k : ℕ} (hk : 1 ≤ k) (xS : ℝ → Fin (k + 1) → ℝ) (lam : ℝ) :
    sliceCoord hk xS 1 lam = oddSlice (xS lam) ∘ oddPermEquiv hk := by rfl

private lemma tendsto_evenSlice_zero {k : ℕ} {xS : ℝ → Fin (k + 1) → ℝ}
    (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun lam ↦ (evenSlice (xS lam), lam)) (𝓝[>] (0 : ℝ)) (𝓝 (0, 0)) := by
  refine Tendsto.prodMk_nhds ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact tendsto_pi_nhds.mpr fun σ ↦ tendsto_pi_nhds.mpr fun j ↦ by
    simpa using tendsto_pi_nhds.mp hx0 (σ.1 j.succ)

private lemma tendsto_oddSlice_zero {k : ℕ} (hk : 1 ≤ k) {xS : ℝ → Fin (k + 1) → ℝ}
    (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun lam ↦ (oddSlice (xS lam) ∘ oddPermEquiv hk, lam))
      (𝓝[>] (0 : ℝ)) (𝓝 (0, 0)) := by
  refine Tendsto.prodMk_nhds ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact tendsto_pi_nhds.mpr fun σ ↦ tendsto_pi_nhds.mpr fun j ↦ by
    simpa using tendsto_pi_nhds.mp hx0 ((oddPermEquiv hk σ).1 j.succ)

/-- Whenever `xS(lam) → 0` as `lam → 0⁺`, `auxImplicitBranch hk F xS lam → 0`. -/
theorem tendsto_auxImplicitBranch_zero {k : ℕ} (hk : 1 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (auxImplicitBranch hk F xS) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨hΨ0, hΨ_sm, _, _⟩ := auxImplicitMap_spec hF ha
  refine tendsto_pi_nhds.mpr fun s ↦ ?_
  rcases fin2_eq_zero_or_one s with rfl | rfl
  · have ht := hΨ_sm.continuousAt.tendsto.comp (tendsto_evenSlice_zero hx0)
    rw [hΨ0] at ht; exact ht
  · have ht := hΨ_sm.continuousAt.tendsto.comp (tendsto_oddSlice_zero hk hx0)
    rw [hΨ0] at ht; exact ht

/-- Eventually in `𝓝[>] 0`, `auxImplicitBranch hk F xS` solves both auxiliary equilibrium
equations `F (y 0, evenSlice (xS lam), lam) = 0` and
`evalOdd hk (fun X ↦ F (y 1, X, lam)) (oddSlice (xS lam)) = 0`. -/
theorem eventually_augAux_eq_zero_auxImplicitBranch {k : ℕ} (hk : 1 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      F (auxImplicitBranch hk F xS lam 0, evenSlice (xS lam), lam) = 0 ∧
      evalOdd hk (fun X ↦ F (auxImplicitBranch hk F xS lam 1, X, lam))
        (oddSlice (xS lam)) = 0 := by
  obtain ⟨_, _, ⟨_, _, U_W, hUW, hex_uniq⟩, _⟩ := auxImplicitMap_spec hF ha
  filter_upwards [(tendsto_evenSlice_zero hx0).eventually hUW,
    (tendsto_oddSlice_zero hk hx0).eventually hUW] with lam hev hodd
  rw [evalOdd_def]
  exact ⟨(hex_uniq.1 _ hev).2, (hex_uniq.1 _ hodd).2⟩

/-- Local uniqueness of the auxiliary branch: any `y : ℝ → Fin 2 → ℝ` tending to `0` at `𝓝[>] 0`
that eventually solves the two auxiliary steady-state equations coincides eventually with
`auxImplicitBranch hk F xS`. -/
theorem eventually_eq_auxImplicitBranch_of_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx0 : Tendsto xS (𝓝[>] (0 : ℝ)) (𝓝 0))
    {y : ℝ → Fin 2 → ℝ} (hy0 : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hsol : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      F (y lam 0, evenSlice (xS lam), lam) = 0 ∧
      evalOdd hk (fun X ↦ F (y lam 1, X, lam)) (oddSlice (xS lam)) = 0) :
    y =ᶠ[𝓝[>] (0 : ℝ)] auxImplicitBranch hk F xS := by
  obtain ⟨_, _, ⟨U_Y, hUY, U_W, hUW, hex_uniq⟩, _⟩ := auxImplicitMap_spec hF ha
  filter_upwards [hsol, (tendsto_pi_nhds.mp hy0 0).eventually hUY,
    (tendsto_pi_nhds.mp hy0 1).eventually hUY,
    (tendsto_evenSlice_zero hx0).eventually hUW,
    (tendsto_oddSlice_zero hk hx0).eventually hUW] with lam hF_zero hy0_mem hy1_mem hev hodd
  ext s; rcases fin2_eq_zero_or_one s with rfl | rfl
  · exact hex_uniq.2 _ hy0_mem _ hev hF_zero.1
  · rw [evalOdd_def] at hF_zero
    exact hex_uniq.2 _ hy1_mem _ hodd hF_zero.2

end AuxImplicitContinuation

/-! ### 2. Grid Expansion, Iterative Truncation, and Universal $O(\lambda^{\bar{p}})$ Bound -/

section UniversalReluctantBound

private abbrev ImplicitVar (k : ℕ) : Type := Unit ⊕ (EvenPerm (k + 1) × Fin k)

private def wToImpVec {k : ℕ} (w : (EvenPerm (k + 1) → Fin k → ℝ) × ℝ) : ImplicitVar k → ℝ
  | Sum.inl () => w.2
  | Sum.inr u => w.1 u.1 u.2

private def impVecToW {k : ℕ} (v : ImplicitVar k → ℝ) :
    (EvenPerm (k + 1) → Fin k → ℝ) × ℝ :=
  (fun σ r ↦ v (Sum.inr (σ, r)), v (Sum.inl ()))

private lemma impVecToW_wToImpVec {k : ℕ} (w : (EvenPerm (k + 1) → Fin k → ℝ) × ℝ) :
    impVecToW (wToImpVec w) = w := by rcases w with ⟨_, _⟩; rfl

private lemma contDiff_impVecToW (k : ℕ) : ContDiff ℝ ∞ (impVecToW (k := k)) :=
  (contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun r ↦
    contDiff_apply ℝ (fun _ : ImplicitVar k ↦ ℝ) (Sum.inr (σ, r))).prodMk
    (contDiff_apply ℝ (fun _ : ImplicitVar k ↦ ℝ) (Sum.inl ()))

private lemma isBigO_of_hasGridExpansion_min {Υ : Finset ℝ} {pBar rMin : ℝ} {w : ℝ → ℝ}
    (hw : HasGridExpansion Υ pBar w) (hr_le : ∀ p ∈ Υ, rMin ≤ p) (hr_pBar : rMin ≤ pBar) :
    w =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ rMin) := by
  obtain ⟨A, ε, hε, hO⟩ := hw.2
  have hsum : (fun lam : ℝ ↦ ∑ p ∈ Υ, A p * lam ^ p) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ rMin) :=
    IsBigO.fun_sum fun p hp ↦ (isBigO_rpow_ge (hr_le p hp)).const_mul_left (A p)
  have hrem : (fun lam : ℝ ↦ w lam - ∑ p ∈ Υ, A p * lam ^ p) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ rMin) :=
    hO.trans (isBigO_rpow_ge (by linarith))
  exact (hrem.add hsum).congr_left fun lam ↦ sub_add_cancel _ _

private lemma hasGridExpansion_of_sub_isBigO {Υ : Finset ℝ} {pBar : ℝ} {f g : ℝ → ℝ}
    (hg : HasGridExpansion Υ pBar g) {δ : ℝ} (hδ : 0 < δ)
    (hO : (fun lam ↦ f lam - g lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (pBar + δ))) :
    HasGridExpansion Υ pBar f := by
  have hrem : HasGridExpansion Υ pBar (fun lam ↦ f lam - g lam) :=
    ⟨hg.1, fun _ ↦ 0, δ, hδ, hO.congr_left fun _ ↦ by simp⟩
  exact (hg.add hrem).congr_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)

/-- Equal grid coefficients up to `q` from a difference bound `O(lam ^ r)` with `q < r`. -/
theorem gridCoeff_eq_of_sub_isBigO_gt {Υ : Finset ℝ} {pBar : ℝ}
    {w₁ w₂ : ℝ → ℝ} (hw₁ : HasGridExpansion Υ pBar w₁) (hw₂ : HasGridExpansion Υ pBar w₂)
    {q r : ℝ} (hq : q ≤ pBar) (hqr : q < r)
    (hO : (fun lam ↦ w₁ lam - w₂ lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ r)) :
    ∀ p ∈ Υ, p ≤ q → gridCoeff Υ pBar w₁ p = gridCoeff Υ pBar w₂ p := by
  let d : ℝ → ℝ := fun lam ↦ w₁ lam - w₂ lam
  have hd : HasGridExpansion Υ pBar d := hw₁.sub hw₂
  have htrunc : ∀ p ∈ Υ, p ≤ q → gridCoeff Υ pBar d p = 0 := by
    rcases hq.eq_or_lt with rfl | hlt
    · obtain ⟨ε, hε, hrem⟩ := hd.exists_isBigO_gridCoeff
      have hrem' : (fun lam ↦ d lam - truncLe Υ q d q lam) =O[𝓝[>] 0]
          (fun lam ↦ lam ^ (q + ε)) :=
        hrem.congr_left fun lam ↦ by rw [truncLe_pBar_eq_sum hd.1]
      let r' : ℝ := min r (q + ε)
      have hsub : (fun lam ↦ truncLe Υ q d q lam - truncLe Υ q 0 q lam) =O[𝓝[>] 0]
          (fun lam ↦ lam ^ r') :=
        ((hO.trans (isBigO_rpow_ge (min_le_left _ _))).sub
          (hrem'.trans (isBigO_rpow_ge (min_le_right _ _)))).congr_left fun lam ↦ by
            simp only [truncLe_zero]; ring
      intro p hp hpq
      simpa using (truncLe_eq_of_sub_isBigO_gt (lt_min hqr (by linarith)) hsub).1 p hp hpq
    · have hrem := hd.isBigO_sub_truncLe_nextGridExp q
      let r' : ℝ := min r (nextGridExp Υ pBar q)
      have hsub : (fun lam ↦ truncLe Υ pBar d q lam - truncLe Υ pBar 0 q lam) =O[𝓝[>] 0]
          (fun lam ↦ lam ^ r') :=
        ((hO.trans (isBigO_rpow_ge (min_le_left _ _))).sub
          (hrem.trans (isBigO_rpow_ge (min_le_right _ _)))).congr_left fun lam ↦ by
            simp only [truncLe_zero]; ring
      intro p hp hpq
      simpa using (truncLe_eq_of_sub_isBigO_gt
        (lt_min hqr (lt_nextGridExp Υ pBar hlt)) hsub).1 p hp hpq
  intro p hp hpq
  have hz := htrunc p hp hpq
  dsimp [d] at hz; rw [gridCoeff_sub hw₁ hw₂] at hz; exact sub_eq_zero.mp hz

private lemma continuous_mvPoly_eval {ι : Type*} (P : MvPolynomial ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq => simpa only [map_add, ← Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X, ← Pi.mul_def] using hp.mul (continuous_apply i)

/-- Grid-expansion transfer along `sliceCoord`. -/
theorem hasGridExpansion_sliceCoord {k : ℕ} (hk : 1 ≤ k)
    {xS : ℝ → Fin (k + 1) → ℝ} {Υ : Finset ℝ} {pBar : ℝ}
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ pBar (fun lam ↦ xS lam i))
    (s : Fin 2) (σ : EvenPerm (k + 1)) (r : Fin k) :
    HasGridExpansion Υ pBar (fun lam ↦ sliceCoord hk xS s lam σ r) := by
  rcases fin2_eq_zero_or_one s with rfl | rfl
  · simpa [sliceCoord] using hw (σ.1 r.succ)
  · simpa [sliceCoord] using hw ((oddPermEquiv hk σ).1 r.succ)

private lemma isBigO_rpow_nat_mul {r : ℝ} (m : ℕ) :
    (fun lam : ℝ ↦ (lam ^ r) ^ m) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ ((m : ℝ) * r)) := by
  refine EventuallyEq.isBigO (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
  dsimp only; rw [← Real.rpow_natCast (lam ^ r) m, ← Real.rpow_mul hlam.le, mul_comm]

private lemma isBigO_norm_pi_rpow {ι : Type*} [Fintype ι] {v : ℝ → ι → ℝ} {r : ℝ}
    (hv : ∀ i : ι, (fun lam ↦ v lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ r)) :
    (fun lam ↦ ‖v lam‖) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ r) := by
  classical
  choose C hC using fun i : ι ↦ (hv i).bound
  let C_tot : ℝ := ∑ i : ι, max 0 (C i)
  refine isBigO_iff.mpr ⟨C_tot, ?_⟩
  have hall : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ i : ι, ‖v lam i‖ ≤ C i * ‖lam ^ r‖ :=
    Filter.eventually_all.mpr hC
  filter_upwards [hall] with lam hlam
  rw [Real.norm_of_nonneg (norm_nonneg (v lam))]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
    (norm_nonneg _))).mpr fun i ↦ ?_
  calc ‖v lam i‖ ≤ max 0 (C i) * ‖lam ^ r‖ :=
        (hlam i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ ≤ C_tot * ‖lam ^ r‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j ↦ max 0 (C j)) (fun _ _ ↦ le_max_left _ _)
            (Finset.mem_univ i)) (norm_nonneg _)

/-- Uniform lower exponent bound `rMin > 0` and jet truncation order `K ≥ M` satisfying
`asynchronyOrder xS + 1 ≤ (K + 1) * rMin` for any closed exponent grid supporting `xS`. -/
theorem exists_closedGrid_rMin_and_jetOrder {k : ℕ} (hk : 1 ≤ k)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i))
    (M : ℕ) :
    ∃ (rMin : ℝ) (K : ℕ),
      0 < rMin ∧ (∀ p ∈ Υ, rMin ≤ p) ∧ rMin ≤ asynchronyOrder xS ∧
        M ≤ K ∧ asynchronyOrder xS + 1 ≤ ((K + 1 : ℕ) : ℝ) * rMin := by
  let pBar : ℝ := asynchronyOrder xS
  have hpBar_mem : pBar ∈ Υ := asynchronyOrder_mem_of_isClosedExponentGrid (by omega) hx hΥ hw
  let rMin : ℝ := min (Υ.min' ⟨pBar, hpBar_mem⟩) 1
  have hrMin_pos : 0 < rMin :=
    lt_min (hΥ.1 _ (Finset.min'_mem Υ ⟨pBar, hpBar_mem⟩)).1 zero_lt_one
  have hrMin_le : ∀ p ∈ Υ, rMin ≤ p := fun p hp ↦
    (min_le_left _ _).trans (Finset.min'_le Υ p hp)
  have hrMin_pBar : rMin ≤ pBar := hrMin_le pBar hpBar_mem
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((pBar + 1) / rMin)
  let K : ℕ := max K₀ M
  have hKM : M ≤ K := le_max_right K₀ M
  have hK_mul : pBar + 1 ≤ ((K + 1 : ℕ) : ℝ) * rMin := by
    have hK₀_le : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left K₀ M
    have h1 : (pBar + 1) / rMin < (K + 1 : ℕ) := by push_cast; linarith
    exact ((div_lt_iff₀ hrMin_pos).mp h1).le
  exact ⟨rMin, K, hrMin_pos, hrMin_le, hrMin_pBar, hKM, hK_mul⟩

/-- Over any closed exponent grid `(Υ, asynchronyOrder xS)` supporting a fully synchrony-breaking
branch `xS` (`2 ≤ k`), both components of `auxImplicitBranch` satisfy `HasGridExpansion`. -/
theorem hasGridExpansion_auxImplicitBranch {k : ℕ} (hk : 2 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i))
    (s : Fin 2) :
    HasGridExpansion Υ (asynchronyOrder xS)
      (fun lam ↦ auxImplicitBranch (by omega) F xS lam s) := by
  let pBar : ℝ := asynchronyOrder xS
  have hpBar : 0 < pBar := asynchronyOrder_pos (by omega) hx
  obtain ⟨rMin, K₀, hrMin_pos, hrMin_le, hrMin_pBar, _, hK₀_mul⟩ :=
    exists_closedGrid_rMin_and_jetOrder (by omega) hx hΥ hw 0
  obtain ⟨hΨ0, hΨ_sm, _, _⟩ := auxImplicitMap_spec hF ha
  let g : (ImplicitVar k → ℝ) → ℝ := auxImplicitMap k F ∘ impVecToW
  have himp0 : impVecToW (k := k) 0 = (0, 0) := rfl
  have hg_sm : ContDiffAt ℝ ∞ g 0 :=
    ContDiffAt.comp (0 : ImplicitVar k → ℝ) (himp0 ▸ hΨ_sm) (contDiff_impVecToW k).contDiffAt
  let P : MvPolynomial (ImplicitVar k) ℝ := mvTaylorPoly K₀ g
  have hP0 : MvPolynomial.constantCoeff P = 0 := by
    rw [constantCoeff_mvTaylorPoly]; exact hΨ0
  let v : ℝ → ImplicitVar k → ℝ := fun lam ↦ wToImpVec (sliceCoord (by omega) xS s lam, lam)
  have hv_grid : ∀ u : ImplicitVar k, HasGridExpansion Υ pBar (fun lam ↦ v lam u) := by
    rintro (⟨⟩ | ⟨σ, r⟩)
    · exact HasGridExpansion.id_lam hΥ
    · exact hasGridExpansion_sliceCoord (by omega) hw s σ r
  have hpoly_grid : HasGridExpansion Υ pBar (fun lam ↦ MvPolynomial.eval (v lam) P) :=
    HasGridExpansion.mvPolynomial_zero_const hΥ hpBar hP0 hv_grid
  have hv_O : ∀ u : ImplicitVar k, (fun lam ↦ v lam u) =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
    fun u ↦ isBigO_of_hasGridExpansion_min (hv_grid u) hrMin_le hrMin_pBar
  have hv_norm_O : (fun lam ↦ ‖v lam‖) =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
    isBigO_norm_pi_rpow hv_O
  have hv_tend : Tendsto v (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (hv_norm_O.trans_tendsto (tendsto_rpow_nhdsGT hrMin_pos))
  have hrem_O : (fun lam ↦ g (v lam) - MvPolynomial.eval (v lam) P) =O[𝓝[>] 0]
      (fun lam ↦ lam ^ (pBar + 1)) := by
    have hcomp := (mvTaylorPoly_isBigO_at K₀ hg_sm).comp_tendsto hv_tend
    have hpow := (hv_norm_O.pow (K₀ + 1)).trans
      ((isBigO_rpow_nat_mul (K₀ + 1)).trans (isBigO_rpow_ge hK₀_mul))
    exact hcomp.trans hpow
  have hg_eq : ∀ lam, g (v lam) = auxImplicitBranch (by omega) F xS lam s := fun lam ↦ by
    dsimp [g, v]; rw [impVecToW_wToImpVec]
    rcases fin2_eq_zero_or_one s with rfl | rfl <;> rfl
  exact (hasGridExpansion_of_sub_isBigO hpoly_grid zero_lt_one hrem_O).congr_eventuallyEq
    (Eventually.of_forall hg_eq)

/-- Truncated Taylor steady-state residual `O(lam ^ (asynchronyOrder xS + 1))` along
`auxImplicitBranch`. -/
theorem auxBranch_eq_isBigO {k : ℕ} (hk : 2 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i))
    {K : ℕ} {rMin : ℝ} (hrMin_pos : 0 < rMin) (hrMin_le : ∀ p ∈ Υ, rMin ≤ p)
    (hrMin_pBar : rMin ≤ asynchronyOrder xS)
    (hK_mul : asynchronyOrder xS + 1 ≤ ((K + 1 : ℕ) : ℝ) * rMin) (s : Fin 2) :
    let J := auxJetExtract k K F
    let Q := auxJetSlicePoly k K J
    let y := fun lam ↦ auxImplicitBranch (by omega) F xS lam s
    let X := sliceCoord (by omega) xS s
    (fun lam ↦ deriv (fun Y ↦ F (Y, 0, 0)) 0 * y lam +
      ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
        evalHalfPoly (Q l m) (X lam) * y lam ^ l * lam ^ m) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (asynchronyOrder xS + 1)) := by
  intro J Q y X
  have hy_grid := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw s
  have hx0 : Tendsto xS (𝓝[>] 0) (𝓝 0) :=
    HasPuiseuxAnsatz.tendsto_zero (by omega) hx ⟨Υ, hΥ.1, hw⟩
  have hF_ev := eventually_augAux_eq_zero_auxImplicitBranch (by omega) hF ha hx0
  have hF_zero : ∀ᶠ lam in 𝓝[>] (0 : ℝ), F (y lam, X lam, lam) = 0 := by
    filter_upwards [hF_ev] with lam hlam
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · exact hlam.1
    · simpa [y, X, sliceCoord, evalOdd_def] using hlam.2
  let p_in : ℝ → ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ := fun lam ↦ (y lam, X lam, lam)
  have hy_O : y =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
    isBigO_of_hasGridExpansion_min hy_grid hrMin_le hrMin_pBar
  have hlam_O : (fun lam : ℝ ↦ lam) =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
    isBigO_of_hasGridExpansion_min (HasGridExpansion.id_lam hΥ) hrMin_le hrMin_pBar
  have hX_O : (fun lam ↦ ‖X lam‖) =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) := by
    let uncurX : ℝ → (EvenPerm (k + 1) × Fin k) → ℝ := fun lam u ↦ X lam u.1 u.2
    have huncur : (fun lam ↦ ‖uncurX lam‖) =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
      isBigO_norm_pi_rpow fun u ↦ isBigO_of_hasGridExpansion_min
        (hasGridExpansion_sliceCoord (by omega) hw s u.1 u.2) hrMin_le hrMin_pBar
    refine huncur.congr_left fun lam ↦ le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (X lam))).mpr fun ⟨σ, r⟩ ↦ ?_
      exact (norm_le_pi_norm (X lam σ) r).trans (norm_le_pi_norm (X lam) σ)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (uncurX lam))).mpr fun σ ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg (uncurX lam))).mpr fun r ↦ ?_
      exact norm_le_pi_norm (uncurX lam) (σ, r)
  have hp_norm_O : (fun lam ↦ ‖p_in lam‖) =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) := by
    have hsum_O := (hy_O.norm_left.add hX_O).add hlam_O.norm_left
    refine (isBigO_of_le (𝓝[>] 0) fun lam ↦ ?_).trans hsum_O
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    have h1 : ‖(X lam, lam)‖ ≤ ‖X lam‖ + ‖lam‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have h2 : ‖p_in lam‖ ≤ ‖y lam‖ + ‖(X lam, lam)‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    linarith
  have hp_tend : Tendsto p_in (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hp_norm_O.trans_tendsto (tendsto_rpow_nhdsGT hrMin_pos))
  have htaylor := (auxResponse_taylor_expansion K hF).2.2.2.comp_tendsto hp_tend
  have hpow := (hp_norm_O.pow (K + 1)).trans
    ((isBigO_rpow_nat_mul (K + 1)).trans (isBigO_rpow_ge hK_mul))
  refine (htaylor.trans hpow).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [hF_zero] with lam h0
  dsimp only [Function.comp_apply, p_in]; rw [h0]; ring

/-- Remainder bound `O(lam ^ (q + rMin))` when replacing `y` by strict truncation
`truncLt Υ pBar y q` in the polynomial slice sum (`main.tex` lines 689–695). -/
theorem truncReplacement_isBigO {k : ℕ} (hk : 2 ≤ k)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i))
    {rMin : ℝ} (hrMin_pos : 0 < rMin) (hrMin_le : ∀ p ∈ Υ, rMin ≤ p)
    (hrMin_pBar : rMin ≤ asynchronyOrder xS)
    {y : ℝ → ℝ} (hy : HasGridExpansion Υ (asynchronyOrder xS) y)
    {Q : ℕ → ℕ → MvPolynomial (EvenPerm (k + 1) × Fin k) ℝ}
    (hQ10 : MvPolynomial.constantCoeff (Q 1 0) = 0)
    (K : ℕ) (s : Fin 2) {q : ℝ} (hq : q ≤ asynchronyOrder xS) :
    let X := sliceCoord (by omega) xS s
    (fun lam ↦
      (∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
        evalHalfPoly (Q l m) (X lam) * y lam ^ l * lam ^ m) -
      (∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
        evalHalfPoly (Q l m) (X lam) * (truncLt Υ (asynchronyOrder xS) y q lam) ^ l * lam ^ m))
      =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (q + rMin)) := by
  intro X
  let pBar := asynchronyOrder xS
  have hpBar : 0 < pBar := asynchronyOrder_pos (by omega) hx
  let yLt := truncLt Υ pBar y q
  have hdiff_O : (fun lam ↦ y lam - yLt lam) =O[𝓝[>] 0] (fun lam ↦ lam ^ q) :=
    hy.isBigO_sub_truncLt hq
  have hy_rMin : y =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
    isBigO_of_hasGridExpansion_min hy hrMin_le hrMin_pBar
  have hyLt_rMin : yLt =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
    IsBigO.fun_sum fun p hp ↦
      (isBigO_rpow_ge (hrMin_le p (Finset.mem_filter.mp hp).1)).const_mul_left _
  have hrMin_1 : (fun lam : ℝ ↦ lam ^ rMin) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    (isBigO_rpow_ge hrMin_pos.le).congr_right fun lam ↦ Real.rpow_zero lam
  have hy_1 : y =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := hy_rMin.trans hrMin_1
  have hyLt_1 : yLt =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := hyLt_rMin.trans hrMin_1
  have hlam_rMin : (fun lam : ℝ ↦ lam) =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
    isBigO_of_hasGridExpansion_min (HasGridExpansion.id_lam hΥ) hrMin_le hrMin_pBar
  have hlam_1 : (fun lam : ℝ ↦ lam) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := hlam_rMin.trans hrMin_1
  have hX_tend : Tendsto (fun lam ↦ Function.uncurry (X lam)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun ⟨σ, r⟩ ↦
      (isBigO_of_hasGridExpansion_min (hasGridExpansion_sliceCoord (by omega) hw s σ r)
        hrMin_le hrMin_pBar).trans_tendsto (tendsto_rpow_nhdsGT hrMin_pos)
  have hQ_1 : ∀ l m, (fun lam ↦ evalHalfPoly (Q l m) (X lam)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    fun l m ↦ by
      have ht := (continuous_mvPoly_eval (Q l m)).tendsto 0 |>.comp hX_tend
      refine (ht.isBigO_one ℝ).congr_left fun lam ↦ ?_
      rw [evalHalfPoly_apply]; rfl
  have hprod_rpow : (fun lam : ℝ ↦ lam ^ q * lam ^ rMin) =O[𝓝[>] 0] (fun lam ↦ lam ^ (q + rMin)) :=
    EventuallyEq.isBigO (eventually_pos_nhdsGT.mono fun lam hlam ↦ (Real.rpow_add hlam q rMin).symm)
  simp_rw [← Finset.sum_sub_distrib]
  refine IsBigO.fun_sum fun l _ ↦ IsBigO.fun_sum fun m _ ↦ ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · simpa only [pow_zero, sub_self] using isBigO_zero (fun lam : ℝ ↦ lam ^ (q + rMin)) (𝓝[>] 0)
  · have hpow_diff : ∀ a b : ℝ,
        a ^ l - b ^ l = (a - b) * ∑ j ∈ Finset.range l, a ^ j * b ^ (l - 1 - j) := fun a b ↦ by
      rw [mul_comm, geom_sum₂_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl_pos) with rfl | hl2
      · have hQ10_grid : HasGridExpansion Υ pBar (fun lam ↦ evalHalfPoly (Q 1 0) (X lam)) := by
          refine (HasGridExpansion.mvPolynomial_zero_const hΥ hpBar hQ10
            fun u ↦ hasGridExpansion_sliceCoord (by omega) hw s u.1 u.2).congr_eventuallyEq
            (Eventually.of_forall fun lam ↦ ?_)
          dsimp only; rw [evalHalfPoly_apply]; rfl
        have hQ10_rMin := isBigO_of_hasGridExpansion_min hQ10_grid hrMin_le hrMin_pBar
        refine (((hQ10_rMin.mul hdiff_O).congr_right fun _ ↦ mul_comm _ _).trans
          hprod_rpow).congr_left fun lam ↦ by simp; ring
      · have hgeom_rMin : (fun lam ↦ ∑ j ∈ Finset.range l,
            y lam ^ j * yLt lam ^ (l - 1 - j)) =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
          IsBigO.fun_sum fun j _ ↦ by
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · obtain ⟨t, ht⟩ : ∃ t, l - 1 = t + 1 := ⟨l - 2, by omega⟩
              exact (((hyLt_1.pow t).mul hyLt_rMin).congr_right fun _ ↦ by ring).congr_left
                fun lam ↦ by simp [ht, _root_.pow_succ]
            · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj_pos
              have htail : (fun lam ↦ y lam ^ t * yLt lam ^ (l - 1 - (1 + t))) =O[𝓝[>] 0]
                  (fun _ ↦ (1 : ℝ)) :=
                ((hy_1.pow t).mul (hyLt_1.pow (l - 1 - (1 + t)))).congr_right fun _ ↦ by ring
              exact ((hy_rMin.mul htail).congr_right fun _ ↦ by ring).congr_left fun lam ↦ by
                rw [add_comm 1 t, _root_.pow_succ]; ring
        have hmain := ((hQ_1 l 0).mul (hdiff_O.mul hgeom_rMin)).congr_right fun _ ↦ one_mul _
        refine (hmain.trans hprod_rpow).congr_left fun lam ↦ ?_
        rw [pow_zero, mul_one, mul_one, ← mul_sub, hpow_diff]
    · have hgeom_1 : (fun lam ↦ ∑ j ∈ Finset.range l,
          y lam ^ j * yLt lam ^ (l - 1 - j)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
        IsBigO.fun_sum fun j _ ↦
          ((hy_1.pow j).mul (hyLt_1.pow (l - 1 - j))).congr_right fun _ ↦ by ring
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm_pos
      have hlam_m : (fun lam : ℝ ↦ lam ^ (1 + t)) =O[𝓝[>] 0] (fun lam ↦ lam ^ rMin) :=
        (((hlam_1.pow t).mul hlam_rMin).congr_right fun _ ↦ by ring).congr_left fun lam ↦ by
          rw [add_comm 1 t, _root_.pow_succ]
      have hmain : _ =O[𝓝[>] 0] (fun lam : ℝ ↦ lam ^ q * lam ^ rMin) :=
        (((hQ_1 l (1 + t)).mul (hdiff_O.mul hgeom_1)).mul hlam_m).congr_right fun _ ↦ by ring
      refine (hmain.trans hprod_rpow).congr_left fun lam ↦ ?_
      have hsub : evalHalfPoly (Q l (1 + t)) (X lam) * y lam ^ l * lam ^ (1 + t) -
          evalHalfPoly (Q l (1 + t)) (X lam) * yLt lam ^ l * lam ^ (1 + t) =
          evalHalfPoly (Q l (1 + t)) (X lam) * (y lam ^ l - yLt lam ^ l) * lam ^ (1 + t) := by
        ring
      rw [hsub, hpow_diff]

/-- Iterative truncation step: for any `q ∈ Υ` with
`q < asynchronyOrder xS`, equality of strict truncations `[y_0]_{< q} = [y_1]_{< q}` implies
equality of inclusive truncations `[y_0]_{≤ q} = [y_1]_{≤ q}` and coefficients up to `q`. -/
theorem truncLe_auxImplicitBranch_eq_of_truncLt_eq {k : ℕ} (hk : 2 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i))
    {q : ℝ} (hq : q < asynchronyOrder xS)
    (hLt : truncLt Υ (asynchronyOrder xS)
        (fun lam ↦ auxImplicitBranch (by omega) F xS lam 0) q =
      truncLt Υ (asynchronyOrder xS)
        (fun lam ↦ auxImplicitBranch (by omega) F xS lam 1) q) :
    (∀ p ∈ Υ, p ≤ q →
      gridCoeff Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam 0) p =
        gridCoeff Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam 1) p) ∧
    truncLe Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam 0) q =
      truncLe Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam 1) q := by
  let pBar : ℝ := asynchronyOrder xS
  obtain ⟨rMin, K, _, hrMin_le, hrMin_pBar, _, hK_mul⟩ :=
    exists_closedGrid_rMin_and_jetOrder (by omega) hx hΥ hw 0
  have hrMin_pos : 0 < rMin := by
    have hpBar : 0 < pBar := asynchronyOrder_pos (by omega) hx
    have hpBar_mem : pBar ∈ Υ := asynchronyOrder_mem_of_isClosedExponentGrid (by omega) hx hΥ hw
    exact lt_of_lt_of_le (by linarith [hrMin_le pBar hpBar_mem] : 0 < rMin) le_rfl
  let J := auxJetExtract k K F
  let Q := auxJetSlicePoly k K J
  let a := deriv (fun Y ↦ F (Y, 0, 0)) 0
  let y₀ := fun lam ↦ auxImplicitBranch (by omega) F xS lam 0
  let y₁ := fun lam ↦ auxImplicitBranch (by omega) F xS lam 1
  have hy₀ := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw 0
  have hy₁ := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw 1
  let r : ℝ := min (nextGridExp Υ pBar q) (q + rMin)
  have hqr : q < r := lt_min (lt_nextGridExp Υ pBar hq) (by linarith)
  have hr_next : r ≤ nextGridExp Υ pBar q := min_le_left _ _
  have hr_qMin : r ≤ q + rMin := min_le_right _ _
  have hr_pBar : r ≤ pBar := hr_next.trans (nextGridExp_le hΥ.1)
  have heq0 := (auxBranch_eq_isBigO hk hF ha hx hΥ hw hrMin_pos hrMin_le hrMin_pBar hK_mul 0).trans
    (isBigO_rpow_ge (by linarith : r ≤ pBar + 1))
  have heq1 := (auxBranch_eq_isBigO hk hF ha hx hΥ hw hrMin_pos hrMin_le hrMin_pBar hK_mul 1).trans
    (isBigO_rpow_ge (by linarith : r ≤ pBar + 1))
  have hQ10 : MvPolynomial.constantCoeff (Q 1 0) = 0 :=
    constantCoeff_auxJetSlicePoly_one_zero k K J
  have hrep0 := (truncReplacement_isBigO hk hx hΥ hw hrMin_pos hrMin_le hrMin_pBar hy₀ hQ10 K 0
    hq.le).trans (isBigO_rpow_ge hr_qMin)
  have hrep1 := (truncReplacement_isBigO hk hx hΥ hw hrMin_pos hrMin_le hrMin_pBar hy₁ hQ10 K 1
    hq.le).trans (isBigO_rpow_ge hr_qMin)
  have hx0 : Tendsto xS (𝓝[>] 0) (𝓝 0) :=
    HasPuiseuxAnsatz.tendsto_zero (by omega) hx ⟨Υ, hΥ.1, hw⟩
  have hyLt_1 : truncLt Υ pBar y₀ q =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    (IsBigO.fun_sum fun p hp ↦
      (isBigO_rpow_ge (hrMin_le p (Finset.mem_filter.mp hp).1)).const_mul_left _).trans
      ((isBigO_rpow_ge hrMin_pos.le).congr_right fun lam ↦ Real.rpow_zero lam)
  have hlam_1 : (fun lam : ℝ ↦ lam) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    ((isBigO_of_hasGridExpansion_min (HasGridExpansion.id_lam hΥ) hrMin_le hrMin_pBar).trans
      ((isBigO_rpow_ge hrMin_pos.le).congr_right fun lam ↦ Real.rpow_zero lam))
  have hvand_O : (fun lam ↦ ∏ i : Fin (k + 1), ∏ j ∈ Finset.Iio i, (xS lam i - xS lam j))
      =O[𝓝[>] 0] (fun lam ↦ lam ^ r) :=
    (hasAsymptoticPower_vandermondeProd hx).isBigO.trans (isBigO_rpow_ge hr_pBar)
  have hLt' : truncLt Υ pBar y₀ q = truncLt Υ pBar y₁ q := hLt
  have hTdiff_O : (fun lam ↦
      (∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
        evalHalfPoly (Q l m) (sliceCoord (by omega) xS 0 lam) *
          (truncLt Υ pBar y₀ q lam) ^ l * lam ^ m) -
      (∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
        evalHalfPoly (Q l m) (sliceCoord (by omega) xS 1 lam) *
          (truncLt Υ pBar y₁ q lam) ^ l * lam ^ m)) =O[𝓝[>] 0] (fun lam ↦ lam ^ r) := by
    simp_rw [hLt', ← Finset.sum_sub_distrib]
    refine IsBigO.fun_sum fun l _ ↦ IsBigO.fun_sum fun m _ ↦ ?_
    obtain ⟨S_lm, hS_lm⟩ := exists_mul_vandermondePoly_of_isHalfSymmetricPoly (k := k) (R := ℝ)
      (by omega) (isHalfSymmetricPoly_auxJetSlicePoly k K J l m)
    have hS_1 : (fun lam ↦ MvPolynomial.eval (xS lam) S_lm) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
      ((continuous_mvPoly_eval S_lm).tendsto 0 |>.comp hx0).isBigO_one ℝ
    have hpow_1 : (fun lam ↦ (truncLt Υ pBar y₁ q lam) ^ l * lam ^ m) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ)) := by
      have hy1_1 : truncLt Υ pBar y₁ q =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := hLt ▸ hyLt_1
      exact ((hy1_1.pow l).mul (hlam_1.pow m)).congr_right fun _ ↦ by ring
    have hprod := ((hS_1.mul hvand_O).mul hpow_1).congr_right fun _ ↦ by ring
    refine hprod.congr_left fun lam ↦ ?_
    have hd := eval_diffSubstPoly (k := k) (R := ℝ) (by omega) (Q l m) (xS lam)
    rw [hS_lm, map_mul, eval_vandermondePoly] at hd
    have hslice0 : sliceCoord (by omega) xS 0 lam = evenSlice (xS lam) := rfl
    have hslice1 : evalHalfPoly (Q l m) (sliceCoord (by omega) xS 1 lam) =
        evalOdd (by omega) (evalHalfPoly (Q l m)) (oddSlice (xS lam)) := by
      rw [evalOdd_def]; rfl
    rw [hslice0, hslice1, ← sub_mul, ← sub_mul, ← hd]; ring
  have htr0 := (hy₀.isBigO_sub_truncLe_nextGridExp q).trans (isBigO_rpow_ge hr_next)
  have htr1 := (hy₁.isBigO_sub_truncLe_nextGridExp q).trans (isBigO_rpow_ge hr_next)
  have ha_sub : (fun lam ↦ a * (truncLe Υ pBar y₀ q lam - truncLe Υ pBar y₁ q lam))
      =O[𝓝[>] 0] (fun lam ↦ lam ^ r) := by
    have hcomb := (((heq0.sub heq1).sub (hrep0.sub hrep1)).sub hTdiff_O).sub
      ((htr0.sub htr1).const_mul_left a)
    exact hcomb.congr_left fun lam ↦ by ring
  have hsub : (fun lam ↦ truncLe Υ pBar y₀ q lam - truncLe Υ pBar y₁ q lam)
      =O[𝓝[>] 0] (fun lam ↦ lam ^ r) :=
    (ha_sub.const_mul_left a⁻¹).congr_left fun lam ↦ inv_mul_cancel_left₀ ha _
  exact truncLe_eq_of_sub_isBigO_gt hqr hsub

/-- By induction over the exponent grid `Υ`, `[y_0]_{≤ q} = [y_1]_{≤ q}` and all grid coefficients
`B_{0, p} = B_{1, p}` agree for every `q ∈ Υ` strictly below `asynchronyOrder xS`. -/
theorem truncLe_auxImplicitBranch_eq_of_lt {k : ℕ} (hk : 2 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i)) :
    (∀ p ∈ Υ, p < asynchronyOrder xS →
      gridCoeff Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam 0) p =
        gridCoeff Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam 1) p) ∧
    (∀ q ∈ Υ, q < asynchronyOrder xS →
      truncLe Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam 0) q =
        truncLe Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam 1) q) := by
  let pBar := asynchronyOrder xS
  let y₀ := fun lam ↦ auxImplicitBranch (by omega) F xS lam 0
  let y₁ := fun lam ↦ auxImplicitBranch (by omega) F xS lam 1
  have hind : ∀ n : ℕ, ∀ q ∈ Υ, (Υ.filter (· < q)).card = n → q < pBar →
      (∀ p ∈ Υ, p ≤ q → gridCoeff Υ pBar y₀ p = gridCoeff Υ pBar y₁ p) ∧
        truncLe Υ pBar y₀ q = truncLe Υ pBar y₁ q := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hqΥ hcard hq_lt
      have hLt : truncLt Υ pBar y₀ q = truncLt Υ pBar y₁ q := by
        ext lam; rw [truncLt_def, truncLt_def]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rcases Finset.mem_filter.mp hp with ⟨hpΥ, hpq⟩
        have hsub : Υ.filter (· < p) ⊂ Υ.filter (· < q) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
          · rcases Finset.mem_filter.mp hr with ⟨hrΥ, hrp⟩
            exact Finset.mem_filter.mpr ⟨hrΥ, hrp.trans hpq⟩
          · have hp_mem : p ∈ Υ.filter (· < q) := Finset.mem_filter.mpr ⟨hpΥ, hpq⟩
            rw [← heq] at hp_mem
            exact lt_irrefl p (Finset.mem_filter.mp hp_mem).2
        have hlt_card : (Υ.filter (· < p)).card < n := hcard ▸ Finset.card_lt_card hsub
        rw [(ih _ hlt_card p hpΥ rfl (hpq.trans hq_lt)).1 p hpΥ le_rfl]
      exact truncLe_auxImplicitBranch_eq_of_truncLt_eq hk hF ha hx hΥ hw hq_lt hLt
  exact ⟨fun p hpΥ hp_lt ↦ (hind _ p hpΥ rfl hp_lt).1 p hpΥ le_rfl,
    fun q hqΥ hq_lt ↦ (hind _ q hqΥ rfl hq_lt).2⟩

/-- **Universal reluctant difference bound**: for *every*
admissible auxiliary response `F` with `deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0` and every fully
synchrony-breaking Puiseux core branch `xS` (`2 ≤ k`), the auxiliary branch difference satisfies
`y_0(lam) - y_1(lam) = O(lam ^ asynchronyOrder xS)`. -/
theorem auxImplicitBranch_sub_isBigO_asynchronyOrder {k : ℕ} (hk : 2 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS) (hA : HasPuiseuxAnsatz xS) :
    (fun lam ↦ auxImplicitBranch (by omega) F xS lam 0 -
      auxImplicitBranch (by omega) F xS lam 1) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ asynchronyOrder xS) := by
  obtain ⟨Υ, hΥ, hw⟩ := HasPuiseuxAnsatz.exists_closedExponentGrid (by omega) hx hA
  let pBar := asynchronyOrder xS
  let y₀ := fun lam ↦ auxImplicitBranch (by omega) F xS lam 0
  let y₁ := fun lam ↦ auxImplicitBranch (by omega) F xS lam 1
  have hy₀ := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw 0
  have hy₁ := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw 1
  have hd : HasGridExpansion Υ pBar (fun lam ↦ y₀ lam - y₁ lam) := hy₀.sub hy₁
  have hcoeff_lt := (truncLe_auxImplicitBranch_eq_of_lt hk hF ha hx hΥ hw).1
  obtain ⟨ε, hε, hrem⟩ := hd.exists_isBigO_gridCoeff
  have hsum_eq : ∀ lam, ∑ p ∈ Υ, gridCoeff Υ pBar (fun t ↦ y₀ t - y₁ t) p * lam ^ p =
      gridCoeff Υ pBar (fun t ↦ y₀ t - y₁ t) pBar * lam ^ pBar := fun lam ↦ by
    have hpBar_mem : pBar ∈ Υ := asynchronyOrder_mem_of_isClosedExponentGrid (by omega) hx hΥ hw
    rw [Finset.sum_eq_single pBar]
    · intro p hpΥ hne
      have hlt : p < pBar := lt_of_le_of_ne (hΥ.1 p hpΥ).2 hne
      rw [gridCoeff_sub hy₀ hy₁, hcoeff_lt p hpΥ hlt, sub_self, zero_mul]
    · intro hnot; exact absurd hpBar_mem hnot
  have hrem_pBar := hrem.trans (isBigO_rpow_ge (by linarith : pBar ≤ pBar + ε))
  have hlead_pBar : (fun lam : ℝ ↦
      gridCoeff Υ pBar (fun t ↦ y₀ t - y₁ t) pBar * lam ^ pBar) =O[𝓝[>] 0]
      (fun lam ↦ lam ^ pBar) :=
    (isBigO_refl (fun lam : ℝ ↦ lam ^ pBar) _).const_mul_left _
  refine (hrem_pBar.add hlead_pBar).congr_left fun lam ↦ ?_
  rw [← hsum_eq lam]; ring

/-- Membership in `Υ` and nonvanishing grid coefficient from `HasAsymptoticPower w q`. -/
theorem mem_and_gridCoeff_ne_of_hasAsymptoticPower {Υ : Finset ℝ} {pBar q : ℝ} {w : ℝ → ℝ}
    (hw : HasGridExpansion Υ pBar w) (hpow : HasAsymptoticPower w q) (hq : q ≤ pBar) :
    q ∈ Υ ∧ gridCoeff Υ pBar w q ≠ 0 := by
  by_cases hsupp : (gridSupport Υ pBar w).Nonempty
  · have heq := hpow.exp_unique (hw.hasAsymptoticPower_of_nonempty_supp hsupp)
    rw [heq]; exact mem_gridSupport_iff.mp (Finset.min'_mem _ hsupp)
  · obtain ⟨ε, hε, hO⟩ := hw.isBigO_of_gridSupport_eq_empty
      (Finset.not_nonempty_iff_eq_empty.mp hsupp)
    exact False.elim (not_hasAsymptoticPower_of_isBigO_gt hO (by linarith) hpow)

private lemma hasGridExpansion_sum_finset {ι : Type*} {Υ : Finset ℝ} {pBar : ℝ}
    (hΥ : IsExponentGrid Υ pBar) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, HasGridExpansion Υ pBar (f i)) :
    HasGridExpansion Υ pBar (fun lam ↦ ∑ i ∈ s, f i lam) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasGridExpansion.zero hΥ
  | cons a t _ ih =>
    simpa only [Finset.sum_cons] using (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Grid-level properties of `minCompOrder xS` (`2 ≤ k`). -/
theorem minCompOrder_grid_props {k : ℕ} (hk : 2 ≤ k) {xS : ℝ → Fin (k + 1) → ℝ}
    (hx : IsFullySyncBreaking xS) {Υ : Finset ℝ}
    (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i)) :
    minCompOrder xS ∈ Υ ∧
      (∃ i₀ : Fin (k + 1),
        gridCoeff Υ (asynchronyOrder xS) (fun lam ↦ xS lam i₀) (minCompOrder xS) ≠ 0) ∧
      (∀ (i : Fin (k + 1)), ∀ p ∈ Υ, p < minCompOrder xS →
        gridCoeff Υ (asynchronyOrder xS) (fun lam ↦ xS lam i) p = 0) ∧
      (∀ i : Fin (k + 1),
        (fun lam ↦ xS lam i - gridCoeff Υ (asynchronyOrder xS) (fun lam ↦ xS lam i)
          (minCompOrder xS) * lam ^ minCompOrder xS) =o[𝓝[>] (0 : ℝ)]
          (fun lam ↦ lam ^ minCompOrder xS)) ∧
      (∀ i : Fin (k + 1), (fun lam ↦ xS lam i) =O[𝓝[>] (0 : ℝ)]
        (fun lam ↦ lam ^ minCompOrder xS)) := by
  classical
  let pBar := asynchronyOrder xS
  have hA : HasPuiseuxAnsatz xS := ⟨Υ, hΥ.1, hw⟩
  let s₀ := minCompOrder xS
  have hs₀_pos : 0 < s₀ := minCompOrder_pos (by omega) hx hA
  have h2s₀ : 2 * s₀ < pBar := two_mul_minCompOrder_lt_asynchronyOrder (by omega) hx hA
  have hs₀_lt : s₀ < pBar := by linarith
  obtain ⟨i₀, hi₀⟩ := exists_compOrder_eq_minCompOrder (by omega) hx hA
  rw [compOrder_def] at hi₀
  split_ifs at hi₀ with hex
  · have hpow_i₀ : HasAsymptoticPower (fun lam ↦ xS lam i₀) s₀ := by
      dsimp [s₀]; rw [← WithTop.coe_inj.mp hi₀]; exact (Classical.choose_spec hex).2
    obtain ⟨hs₀_mem, hc_i₀⟩ :=
      mem_and_gridCoeff_ne_of_hasAsymptoticPower (hw i₀) hpow_i₀ hs₀_lt.le
    have hzero : ∀ (i : Fin (k + 1)), ∀ p ∈ Υ, p < s₀ →
        gridCoeff Υ pBar (fun lam ↦ xS lam i) p = 0 := fun i p hp hp_lt ↦ by
      by_contra hne
      have hp_supp : p ∈ gridSupport Υ pBar (fun lam ↦ xS lam i) :=
        mem_gridSupport_iff.mpr ⟨hp, hne⟩
      let m_i := (gridSupport Υ pBar (fun lam ↦ xS lam i)).min' ⟨p, hp_supp⟩
      have hm_pos : 0 < m_i := (hΥ.1 m_i (mem_gridSupport_iff.mp (Finset.min'_mem _ _)).1).1
      have hcomp := compOrder_eq_coe_of_hasAsymptoticPower hm_pos
        ((hw i).hasAsymptoticPower_of_nonempty_supp ⟨p, hp_supp⟩)
      have hle1 : s₀ ≤ m_i := WithTop.coe_le_coe.mp
        (hcomp ▸ coe_minCompOrder_le_compOrder (by omega) hx hA i)
      linarith [Finset.min'_le _ p hp_supp]
    have ho : ∀ i : Fin (k + 1), (fun lam ↦ xS lam i -
        gridCoeff Υ pBar (fun lam ↦ xS lam i) s₀ * lam ^ s₀) =o[𝓝[>] (0 : ℝ)]
        (fun lam ↦ lam ^ s₀) := fun i ↦ by
      refine ((hw i).isLittleO_sub_truncLe hs₀_lt).congr_left fun lam ↦ ?_
      have hlt0 : truncLt Υ pBar (fun t ↦ xS t i) s₀ lam = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hpΥ, hlt⟩
          rw [hzero i p hpΥ hlt, zero_mul]
      rw [truncLe_eq_truncLt_add, hlt0, zero_add]
    have hO : ∀ i : Fin (k + 1),
        (fun lam ↦ xS lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ s₀) := fun i ↦
      ((ho i).isBigO.add ((isBigO_refl (fun lam : ℝ ↦ lam ^ s₀) _).const_mul_left _)).congr_left
        fun lam ↦ sub_add_cancel _ _
    exact ⟨hs₀_mem, ⟨i₀, hc_i₀⟩, hzero, ho, hO⟩
  · exact absurd hi₀ (WithTop.coe_lt_top s₀).ne'

/-- Over any closed exponent grid `(Υ, asynchronyOrder xS)` supporting a fully synchrony-breaking
branch `xS` (`2 ≤ k`), the generic auxiliary component order `genericComponentOrder xS` belongs to
`Υ`. -/
theorem genericComponentOrder_mem_closedGrid {k : ℕ} (hk : 2 ≤ k)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i)) :
    genericComponentOrder xS ∈ Υ := by
  classical
  let pBar := asynchronyOrder xS
  have hA : HasPuiseuxAnsatz xS := ⟨Υ, hΥ.1, hw⟩
  obtain ⟨hs₀_mem, _, _, _, _⟩ := minCompOrder_grid_props hk hx hΥ hw
  have h2s₀_lt : 2 * minCompOrder xS < pBar :=
    two_mul_minCompOrder_lt_asynchronyOrder (by omega) hx hA
  have hmin2_mem : min (2 * minCompOrder xS) 1 ∈ Υ := by
    rcases le_or_gt (2 * minCompOrder xS) 1 with hle | hgt
    · rw [min_eq_left hle, two_mul]
      exact hΥ.2.1 _ hs₀_mem _ hs₀_mem (by linarith)
    · rw [min_eq_right hgt.le]
      exact hΥ.2.2 (by linarith)
  rw [genericComponentOrder_def]
  split_ifs with hex
  · rcases le_or_gt (Classical.choose hex) (min (2 * minCompOrder xS) 1) with hle | hgt
    · rw [min_eq_left hle]
      have hsum_grid : HasGridExpansion Υ pBar (fun lam ↦ ∑ i : Fin (k + 1), xS lam i) :=
        hasGridExpansion_sum_finset hΥ.1 Finset.univ fun i _ ↦ hw i
      have hle_pBar : Classical.choose hex ≤ pBar :=
        (hle.trans (min_le_left _ _)).trans h2s₀_lt.le
      exact (mem_and_gridCoeff_ne_of_hasAsymptoticPower hsum_grid
        (Classical.choose_spec hex).2 hle_pBar).1
    · rw [min_eq_right hgt.le]; exact hmin2_mem
  · exact hmin2_mem

/-- Universal lower bound on auxiliary branch exponents: for *every* admissible auxiliary response
`F` with `deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0`, all Puiseux grid coefficients of `auxImplicitBranch`
strictly below `genericComponentOrder xS` vanish. -/
theorem gridCoeff_auxImplicitBranch_eq_zero_of_lt_genericComponentOrder {k : ℕ} (hk : 2 ≤ k)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : IsAdmissibleAuxResponse k F) (ha : deriv (fun Y ↦ F (Y, 0, 0)) 0 ≠ 0)
    {xS : ℝ → Fin (k + 1) → ℝ} (hx : IsFullySyncBreaking xS)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder xS))
    (hw : ∀ i : Fin (k + 1), HasGridExpansion Υ (asynchronyOrder xS) (fun lam ↦ xS lam i))
    (s : Fin 2) :
    (∀ p ∈ Υ, p < genericComponentOrder xS →
      gridCoeff Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam s) p = 0) ∧
    truncLt Υ (asynchronyOrder xS) (fun lam ↦ auxImplicitBranch (by omega) F xS lam s)
      (genericComponentOrder xS) = 0 := by
  classical
  let pBar := asynchronyOrder xS
  let pTilde := genericComponentOrder xS
  have hA : HasPuiseuxAnsatz xS := ⟨Υ, hΥ.1, hw⟩
  have hpTilde_lt : pTilde < pBar := genericComponentOrder_lt_asynchronyOrder (by omega) hx hA
  obtain ⟨rMin, K, hrMin_pos, hrMin_le, hrMin_pBar, _, hK_mul⟩ :=
    exists_closedGrid_rMin_and_jetOrder (by omega) hx hΥ hw 0
  let J := auxJetExtract k K F
  let Q := auxJetSlicePoly k K J
  let a := deriv (fun Y ↦ F (Y, 0, 0)) 0
  let y := fun lam ↦ auxImplicitBranch (by omega) F xS lam s
  let X := sliceCoord (by omega) xS s
  have hy := hasGridExpansion_auxImplicitBranch hk hF ha hx hΥ hw s
  obtain ⟨_, _, _, _, hx_s₀⟩ := minCompOrder_grid_props hk hx hΥ hw
  have hpTilde_le_1 : pTilde ≤ 1 := by
    dsimp [pTilde]; rw [genericComponentOrder_def]; split_ifs
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hpTilde_le_2s₀ : pTilde ≤ 2 * minCompOrder xS := by
    dsimp [pTilde]; rw [genericComponentOrder_def]; split_ifs
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact min_le_left _ _
  have hsum_O : (fun lam ↦ ∑ i : Fin (k + 1), xS lam i) =O[𝓝[>] 0] (fun lam ↦ lam ^ pTilde) := by
    have hsg : HasGridExpansion Υ pBar (fun lam ↦ ∑ i : Fin (k + 1), xS lam i) :=
      hasGridExpansion_sum_finset hΥ.1 Finset.univ fun i _ ↦ hw i
    by_cases hsupp : (gridSupport Υ pBar (fun lam ↦ ∑ i : Fin (k + 1), xS lam i)).Nonempty
    · have hpow := hsg.hasAsymptoticPower_of_nonempty_supp hsupp
      let s_sum := (gridSupport Υ pBar (fun lam ↦ ∑ i : Fin (k + 1), xS lam i)).min' hsupp
      have hs_pos : 0 < s_sum := (hΥ.1 s_sum (mem_gridSupport_iff.mp (Finset.min'_mem _ _)).1).1
      have hex : ∃ r > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin (k + 1), xS lam i) r :=
        ⟨s_sum, hs_pos, hpow⟩
      have hpT_le : pTilde ≤ s_sum := by
        dsimp [pTilde]; rw [genericComponentOrder_def, dite_eq_left hex]
        exact (min_le_left _ _).trans_eq ((Classical.choose_spec hex).2.exp_unique hpow)
      exact hpow.isBigO.trans (isBigO_rpow_ge hpT_le)
    · obtain ⟨ε, hε, hO⟩ := hsg.isBigO_of_gridSupport_eq_empty
        (Finset.not_nonempty_iff_eq_empty.mp hsupp)
      exact hO.trans (isBigO_rpow_ge (by linarith))
  have hX_s₀ : ∀ u : EvenPerm (k + 1) × Fin k,
      (fun lam ↦ X lam u.1 u.2) =O[𝓝[>] 0] (fun lam ↦ lam ^ minCompOrder xS) := fun ⟨σ, r⟩ ↦ by
    rcases fin2_eq_zero_or_one s with rfl | rfl
    · simpa [X, sliceCoord] using hx_s₀ (σ.1 r.succ)
    · simpa only [X, sliceCoord, one_ne_zero, ↓reduceIte, Function.comp_apply, oddSlice_apply,
        permSlice_apply] using hx_s₀ ((oddPermEquiv (by omega) σ).1 r.succ)
  have hQ00_O : (fun lam ↦ evalHalfPoly (Q 0 0) (X lam)) =O[𝓝[>] 0] (fun lam ↦ lam ^ pTilde) := by
    let L := MvPolynomial.homogeneousComponent 1 (Q 0 0)
    let R_q := Q 0 0 - L
    have hL_sym : IsHalfSymmetricPoly L := by
      rw [isHalfSymmetricPoly_iff]; intro π; ext d
      have hinj : Function.Injective (Prod.map π (id : Fin k → Fin k)) :=
        π.injective.prodMap Function.injective_id
      let d' := Finsupp.mapDomain (Prod.map π.symm id) d
      have hd_eq : Finsupp.mapDomain (Prod.map π id) d' = d := by
        dsimp [d']; rw [← Finsupp.mapDomain_comp]
        have hc : Prod.map π (id : Fin k → Fin k) ∘ Prod.map π.symm id = id := by
          ext ⟨_, _⟩ <;> simp
        rw [hc, Finsupp.mapDomain_id]
      have hdeg_eq : d'.degree = d.degree := by
        rw [← hd_eq, Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.weight_apply]
        simpa only [smul_eq_mul, mul_one] using
          (Finsupp.sum_mapDomain_index_inj (h := fun _ c ↦ c) hinj).symm
      conv_lhs =>
        rw [← hd_eq, MvPolynomial.coeff_rename_mapDomain _ hinj,
          MvPolynomial.coeff_homogeneousComponent, hdeg_eq]
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h1
      · have hsymQ := isHalfSymmetricPoly_iff.mp (isHalfSymmetricPoly_auxJetSlicePoly k K J 0 0) π
        have hcQ := MvPolynomial.coeff_rename_mapDomain (Prod.map π id) hinj (Q 0 0) d'
        rw [hsymQ, hd_eq] at hcQ; exact hcQ.symm
      · rfl
    obtain ⟨c, hc⟩ := exists_const_mul_sum_of_isHomogeneous_one hk
      (MvPolynomial.homogeneousComponent_isHomogeneous 1 (Q 0 0)) hL_sym
    have hL_O : (fun lam ↦ evalHalfPoly L (X lam)) =O[𝓝[>] 0] (fun lam ↦ lam ^ pTilde) := by
      refine (hsum_O.const_mul_left c).congr_left fun lam ↦ ?_
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · exact (hc (xS lam)).1.symm
      · simpa [X, sliceCoord, evalOdd_def] using (hc (xS lam)).2.symm
    have hR_O : (fun lam ↦ evalHalfPoly R_q (X lam)) =O[𝓝[>] 0] (fun lam ↦ lam ^ pTilde) := by
      have hev : ∀ lam, evalHalfPoly R_q (X lam) =
          ∑ d ∈ R_q.support, R_q.coeff d * ∏ u ∈ d.support, (X lam u.1 u.2) ^ (d u) :=
        fun lam ↦ by rw [evalHalfPoly_apply, MvPolynomial.eval_eq]; rfl
      refine (IsBigO.fun_sum fun d hd ↦ ?_).congr_left fun lam ↦ (hev lam).symm
      have hd_ne0 : d ≠ 0 := by
        rintro rfl
        have hc0 : R_q.coeff 0 = 0 := by
          change (Q 0 0).coeff 0 - L.coeff 0 = 0
          rw [← MvPolynomial.constantCoeff_eq, constantCoeff_auxJetSlicePoly_zero_zero]
          dsimp [L]; rw [MvPolynomial.coeff_homogeneousComponent]; simp
        exact Finsupp.mem_support_iff.mp hd hc0
      have hd_ne1 : d.degree ≠ 1 := by
        intro h1
        have hc1 : R_q.coeff d = 0 := by
          change (Q 0 0).coeff d - L.coeff d = 0
          dsimp [L]
          rw [MvPolynomial.coeff_homogeneousComponent,
            ite_eq_left_iff.mpr fun h ↦ absurd h1 h, sub_self]
        exact Finsupp.mem_support_iff.mp hd hc1
      have hd_pos : 0 < d.degree := by
        rw [Finsupp.degree_apply]
        obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hd_ne0
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu))
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu)
      have hd2 : (2 : ℝ) ≤ (d.degree : ℝ) := by exact_mod_cast (by omega : 2 ≤ d.degree)
      have hprod_s₀ : ∀ t : Finset (EvenPerm (k + 1) × Fin k),
          (fun lam ↦ ∏ u ∈ t, (X lam u.1 u.2) ^ (d u)) =O[𝓝[>] 0]
            (fun lam ↦ (lam ^ minCompOrder xS) ^ (∑ u ∈ t, d u)) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simpa using isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0)
        | insert u t hut ih =>
          simpa only [Finset.prod_insert hut, Finset.sum_insert hut, pow_add] using
            ((hX_s₀ u).pow (d u)).mul ih
      have hs₀_pos := minCompOrder_pos (by omega) hx hA
      have hdeg_le : pTilde ≤ (d.degree : ℝ) * minCompOrder xS :=
        hpTilde_le_2s₀.trans (mul_le_mul_of_nonneg_right hd2 hs₀_pos.le)
      have hdeg_sum : ∑ u ∈ d.support, d u = d.degree := (Finsupp.degree_apply d).symm
      exact (((hprod_s₀ d.support).trans
        (hdeg_sum ▸ isBigO_rpow_nat_mul d.degree)).trans
        (isBigO_rpow_ge hdeg_le)).const_mul_left (R_q.coeff d)
    refine (hL_O.add hR_O).congr_left fun lam ↦ ?_
    have hsplit : Q 0 0 = L + R_q := by dsimp [R_q]; ring
    rw [evalHalfPoly_apply, evalHalfPoly_apply, evalHalfPoly_apply, hsplit, map_add]
  have hX_tend : Tendsto (fun lam ↦ Function.uncurry (X lam)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun ⟨σ, r⟩ ↦
      (isBigO_of_hasGridExpansion_min (hasGridExpansion_sliceCoord (by omega) hw s σ r)
        hrMin_le hrMin_pBar).trans_tendsto (tendsto_rpow_nhdsGT hrMin_pos)
  have hlam_1 : (fun lam : ℝ ↦ lam) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    (isBigO_of_hasGridExpansion_min (HasGridExpansion.id_lam hΥ) hrMin_le hrMin_pBar).trans
      ((isBigO_rpow_ge hrMin_pos.le).congr_right fun lam ↦ Real.rpow_zero lam)
  have hlam_pTilde : (fun lam : ℝ ↦ lam) =O[𝓝[>] 0] (fun lam ↦ lam ^ pTilde) :=
    (EventuallyEq.isBigO (eventually_pos_nhdsGT.mono fun lam _ ↦ (Real.rpow_one lam).symm)).trans
      (isBigO_rpow_ge hpTilde_le_1)
  have h0m_O : (fun lam ↦ ∑ m ∈ Finset.range (K + 1),
      evalHalfPoly (Q 0 m) (X lam) * lam ^ m) =O[𝓝[>] 0] (fun lam ↦ lam ^ pTilde) :=
    IsBigO.fun_sum fun m _ ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simpa using hQ00_O
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm_pos
        have hQm_1 : (fun lam ↦ evalHalfPoly (Q 0 (1 + t)) (X lam)) =O[𝓝[>] 0]
            (fun _ ↦ (1 : ℝ)) := by
          refine (((continuous_mvPoly_eval (Q 0 (1 + t))).tendsto 0 |>.comp hX_tend).isBigO_one
            ℝ).congr_left fun lam ↦ ?_
          rw [evalHalfPoly_apply]; rfl
        have hm_pT : (fun lam : ℝ ↦ lam ^ (1 + t)) =O[𝓝[>] 0] (fun lam ↦ lam ^ pTilde) :=
          (((hlam_1.pow t).mul hlam_pTilde).congr_right fun _ ↦ by ring).congr_left fun lam ↦ by
            rw [add_comm 1 t, _root_.pow_succ]
        exact (hQm_1.mul hm_pT).congr_right fun _ ↦ one_mul _
  have hind : ∀ n : ℕ, ∀ q ∈ Υ, (Υ.filter (· < q)).card = n → q < pTilde →
      gridCoeff Υ pBar y q = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hqΥ hcard hq_lt
      have hq_pBar : q < pBar := hq_lt.trans hpTilde_lt
      have hLt0 : truncLt Υ pBar y q = 0 := by
        ext lam; rw [truncLt_def, Pi.zero_apply]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rcases Finset.mem_filter.mp hp with ⟨hpΥ, hpq⟩
        have hsub : Υ.filter (· < p) ⊂ Υ.filter (· < q) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
          · rcases Finset.mem_filter.mp hr with ⟨hrΥ, hrp⟩
            exact Finset.mem_filter.mpr ⟨hrΥ, hrp.trans hpq⟩
          · have hp_mem : p ∈ Υ.filter (· < q) := Finset.mem_filter.mpr ⟨hpΥ, hpq⟩
            rw [← heq] at hp_mem; exact lt_irrefl p (Finset.mem_filter.mp hp_mem).2
        rw [ih _ (hcard ▸ Finset.card_lt_card hsub) p hpΥ rfl (hpq.trans hq_lt), zero_mul]
      let r : ℝ := min (nextGridExp Υ pBar q) (min (q + rMin) pTilde)
      have hqr : q < r := lt_min (lt_nextGridExp Υ pBar hq_pBar) (lt_min (by linarith) hq_lt)
      have hr_next : r ≤ nextGridExp Υ pBar q := min_le_left _ _
      have hr_qMin : r ≤ q + rMin := (min_le_right _ _).trans (min_le_left _ _)
      have hr_pTilde : r ≤ pTilde := (min_le_right _ _).trans (min_le_right _ _)
      have heq := (auxBranch_eq_isBigO hk hF ha hx hΥ hw hrMin_pos hrMin_le hrMin_pBar hK_mul
        s).trans (isBigO_rpow_ge (by linarith [hr_pTilde] : r ≤ pBar + 1))
      have hQ10 := constantCoeff_auxJetSlicePoly_one_zero k K J
      have hrep := (truncReplacement_isBigO hk hx hΥ hw hrMin_pos hrMin_le hrMin_pBar hy hQ10 K s
        hq_pBar.le).trans (isBigO_rpow_ge hr_qMin)
      have htrunc_sum_eq : ∀ lam,
          (∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
            evalHalfPoly (Q l m) (X lam) * (truncLt Υ pBar y q lam) ^ l * lam ^ m) =
            ∑ m ∈ Finset.range (K + 1), evalHalfPoly (Q 0 m) (X lam) * lam ^ m := fun lam ↦ by
        rw [hLt0, Finset.sum_eq_single 0]
        · simp
        · intro l _ hl0; exact Finset.sum_eq_zero fun m _ ↦ by simp [zero_pow hl0]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h0
      have h0m_r := (h0m_O.trans (isBigO_rpow_ge hr_pTilde)).congr_left
        fun lam ↦ (htrunc_sum_eq lam).symm
      have htr := (hy.isBigO_sub_truncLe_nextGridExp q).trans (isBigO_rpow_ge hr_next)
      have ha_y : (fun lam ↦ a * (truncLe Υ pBar y q lam - truncLe Υ pBar 0 q lam))
          =O[𝓝[>] 0] (fun lam ↦ lam ^ r) := by
        refine (((heq.sub hrep).sub h0m_r).sub (htr.const_mul_left a)).congr_left fun lam ↦ ?_
        simp only [truncLe_zero]; ring
      have hy_sub : (fun lam ↦ truncLe Υ pBar y q lam - truncLe Υ pBar 0 q lam)
          =O[𝓝[>] 0] (fun lam ↦ lam ^ r) :=
        (ha_y.const_mul_left a⁻¹).congr_left fun lam ↦ inv_mul_cancel_left₀ ha _
      simpa using (truncLe_eq_of_sub_isBigO_gt hqr hy_sub).1 q hqΥ le_rfl
  have hcoeff : ∀ p ∈ Υ, p < pTilde → gridCoeff Υ pBar y p = 0 :=
    fun p hp hp_lt ↦ hind _ p hp rfl hp_lt
  refine ⟨hcoeff, ?_⟩
  ext lam; rw [truncLt_def, Pi.zero_apply]
  exact Finset.sum_eq_zero fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpΥ, hp_lt⟩
    rw [hcoeff p hpΥ hp_lt, zero_mul]

end UniversalReluctantBound

end Papers.arxiv_2311_17186.Hypernetwork
