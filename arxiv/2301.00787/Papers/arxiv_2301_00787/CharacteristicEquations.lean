module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import Papers.arxiv_2301_00787.StageTwoBrackets

/-!
# Stage-II Characteristic Equations and Physical Degrees of Freedom

Formalizes the Stage-II Hamilton-Jacobi characteristic equations `\eqref{CE1}`-`\eqref{CE8}`,
the time-evolution equations for `(h_{ij}, π^{ij}, K_{ij})`, and the physical degrees-of-freedom
count `DOF = (1/2)(12 - 8) = 2`.

## Main declarations

- `kEomRhs`, `piEomRhs`, `stage2BracketOp_neg_kEomRhs`, `stage2BracketOp_kEomRhs`: exact
  Stage-II right-hand sides for `\dot{K}_{ij}` and `\dot{π}^{ij}` linked via
  `stage2BracketOp (-μ)`.
- `stage2_ce1`..`stage2_ce8`, `stage2_time_evolution_eoms`: characteristic equations `dF` from
  `stage2FundDiff` (repairing the `1/2` typo in `\eqref{CE5}` and the `-η^{ij} R_{kl}^{kl}` sign
  in `\eqref{CE6}`).
- `SymIdx3`, `InvolutiveHamIdx`, `symMat3Submodule`, `symMat3LinearEquiv`, `physicalDOFCount`:
  canonical counting of `DOF = 2`.

## Source correspondence & errata

`arXiv:2301.00787v1`, Section II, lines 295-340 (`\eqref{CE1}`-`\eqref{CE8}`, `DOF = 2`).
- `\eqref{CE5}` prints `dπ^{0i} = (1/2) ∂_j π^{ij} dt`; the exact coefficient is `1` (`stage2_ce5`).
- `\eqref{CE6}` prints `-η^{ij} R_{kl}^{kl}`; the off-shell sign is `+η^{ij} R_{kl}^{kl}`
  (`stage2_ce6`).
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

section CharacteristicEquations

/-- Characteristic evolution RHS for `K_{ij}`:
`-(1/2) ∂_i ∂_j h_{00} - R_{ij} + (1/4) η_{ij} R_{kl}{}^{kl}` (`\eqref{CE7}`). -/
def kEomRhs (z : PhasePoint) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  -(1 / 2 : ℝ) • sd3 i (sd3 j z.h00) - ricci3 z.h i j +
    (1 / 4 : ℝ) • eta3 i j • ricciScalar3 z.h

/-- Definitional expansion of `kEomRhs`. -/
theorem kEomRhs_def (z : PhasePoint) (i j : Fin 3) :
    kEomRhs z i j = -(1 / 2 : ℝ) • sd3 i (sd3 j z.h00) - ricci3 z.h i j +
      (1 / 4 : ℝ) • eta3 i j • ricciScalar3 z.h := by rw [kEomRhs]

/-- Pointwise evaluation of `kEomRhs`. -/
@[simp] theorem kEomRhs_apply (z : PhasePoint) (i j : Fin 3) (x : Space3) :
    kEomRhs z i j x = -(1 / 2 : ℝ) * sd3 i (sd3 j z.h00) x - ricci3 z.h i j x +
      (1 / 4 : ℝ) * eta3 i j * ricciScalar3 z.h x := by
  rw [kEomRhs_def]; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

/-- Symmetry of `kEomRhs z` at symmetric phase points `z`. -/
theorem kEomRhs_symm {z : PhasePoint} (hz : IsSymmPhase z) (i j : Fin 3) :
    kEomRhs z i j = kEomRhs z j i := by
  rw [isSymmPhase_iff] at hz
  simp only [kEomRhs_def, sd3_comm i j, ricci3_symm hz.1 i j, eta3_symm i j]

/-- Characteristic evolution RHS for `π^{ij}` (`\eqref{CE6}` with repaired `+η^{ij} R_{kl}^{kl}`):
`η^{ij} ∇² h_{00} - ∂^i ∂^j h_{00} + η^{ij} R_{kl}^{kl} - 2 R^{ij} - (1/μ)[...]`. -/
def piEomRhs (μ : ℝ) (z : PhasePoint) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  (eta3 i j • slap3 z.h00 - sd3 i (sd3 j z.h00)) +
    (eta3 i j • ricciScalar3 z.h - (2 : ℝ) • ricci3 z.h i j) -
    (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      (eps3 i k l • sd3 j (sd3 k (sd3 m (z.h l m))) +
        eps3 j k l • sd3 i (sd3 k (sd3 m (z.h l m)))) +
    (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3,
      (eps3 i k l • sd3 k (slap3 (z.h l j)) + eps3 j k l • sd3 k (slap3 (z.h l i)))

/-- Definitional expansion of `piEomRhs`. -/
theorem piEomRhs_def (μ : ℝ) (z : PhasePoint) (i j : Fin 3) :
    piEomRhs μ z i j =
      (eta3 i j • slap3 z.h00 - sd3 i (sd3 j z.h00)) +
        (eta3 i j • ricciScalar3 z.h - (2 : ℝ) • ricci3 z.h i j) -
        (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
          (eps3 i k l • sd3 j (sd3 k (sd3 m (z.h l m))) +
            eps3 j k l • sd3 i (sd3 k (sd3 m (z.h l m)))) +
        (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3,
          (eps3 i k l • sd3 k (slap3 (z.h l j)) + eps3 j k l • sd3 k (slap3 (z.h l i))) := by
  rw [piEomRhs]

/-- Pointwise identity `piEomRhs μ z i j = -(canonicalHamGrad μ z).h i j`. -/
theorem piEomRhs_eq_neg_canonicalHamGrad_h (μ : ℝ) (z : PhasePoint) (i j : Fin 3) :
    piEomRhs μ z i j = -(canonicalHamGrad μ z).h i j := by
  rw [piEomRhs_def, canonicalHamGrad_def]; dsimp only
  ext x; simp only [neg_apply, add_apply, sub_apply, smul_apply, smul_eq_mul, sum_apply]; ring

private lemma stage2BracketOp_add_fn (μ : ℝ) (a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (fun u v ↦ a u v + b u v) i j =
      stage2BracketOp μ a i j + stage2BracketOp μ b i j := by
  simp only [stage2BracketOp_def, tensorTracePart_def, symTensorTrace3_def, tensorCurlSym_def,
    map_add, smul_add, Finset.sum_add_distrib]; abel

private lemma stage2BracketOp_neg_fn (μ : ℝ) (a : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (fun u v ↦ -a u v) i j = -stage2BracketOp μ a i j := by
  ext x
  simp only [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply,
    tensorCurlSym_apply, neg_apply, map_neg, mul_neg, sub_eq_add_neg, ← neg_add,
    Finset.sum_neg_distrib]

private lemma sum_eps3_symm_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (s : Fin 3 → Fin 3 → M) (hs : ∀ a b, s a b = s b a) (i : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • s a b = 0 := by
  have hneg : (∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • s a b) =
      -(∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • s a b) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [eps3_swap_snd_trd i b a, hs b a, neg_smul]
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
    (by rwa [two_smul, ← eq_neg_iff_add_eq_zero])

private lemma tensorCurlSym_sub (a b : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (fun u v ↦ a u v - b u v) i j = tensorCurlSym a i j - tensorCurlSym b i j := by
  ext x
  simp only [tensorCurlSym_apply, sub_apply, map_sub, mul_sub]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private lemma tensorCurlSym_smul (c : ℝ) (a : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (fun u v ↦ c • a u v) i j = c • tensorCurlSym a i j := by
  simp only [tensorCurlSym_def, map_smul, smul_comm _ c, ← Finset.smul_sum, ← smul_add]

private lemma tensorCurlSym_eta3_smul (S : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (fun a b ↦ eta3 a b • S) i j = 0 := by
  have hleft : (∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (eta3 k j • S)) =
      ∑ m : Fin 3, eps3 i j m • sd3 m S := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hne ↦ by simp [eta3_of_ne hne])
      (fun hmem ↦ (hmem (Finset.mem_univ j)).elim), eta3_self, one_smul]
  have hright : (∑ k : Fin 3, ∑ m : Fin 3, eps3 j k m • sd3 m (eta3 k i • S)) =
      -∑ m : Fin 3, eps3 i j m • sd3 m S := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single i (fun k _ hne ↦ by simp [eta3_of_ne hne])
      (fun hmem ↦ (hmem (Finset.mem_univ i)).elim), eta3_self, one_smul,
      eps3_swap_fst_snd j i m, neg_smul]
  simp only [tensorCurlSym_def, Finset.sum_add_distrib, hleft, hright, add_neg_cancel]

private lemma curl_ricci3_slice (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    (2 : ℝ) • ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (ricci3 h k j) =
      -(∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, eps3 i k l • sd3 j (sd3 k (sd3 m (h l m)))) +
        ∑ k : Fin 3, ∑ l : Fin 3, eps3 i k l • sd3 k (slap3 (h l j)) := by
  have h2R (k : Fin 3) : (2 : ℝ) • ricci3 h k j =
      (∑ r : Fin 3, sd3 k (sd3 r (h j r))) + (∑ r : Fin 3, sd3 j (sd3 r (h k r))) -
        (∑ r : Fin 3, sd3 k (sd3 j (h r r))) - slap3 (h k j) := by
    rw [ricci3_def, smul_smul]; norm_num
  have hl : (2 : ℝ) • ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (ricci3 h k j) =
      ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m ((2 : ℝ) • ricci3 h k j) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_comm (2 : ℝ) (eps3 i k m), ← map_smul]
  rw [hl]; simp_rw [h2R, map_sub, map_add, map_sum, smul_sub, smul_add]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have t1 : (∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • ∑ r : Fin 3,
      sd3 m (sd3 k (sd3 r (h j r)))) = 0 :=
    sum_eps3_symm_eq_zero (fun a b ↦ ∑ r : Fin 3, sd3 b (sd3 a (sd3 r (h j r))))
      (fun a b ↦ Finset.sum_congr rfl fun r _ ↦ sd3_comm b a _) i
  have t3 : (∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • ∑ r : Fin 3,
      sd3 m (sd3 k (sd3 j (h r r)))) = 0 :=
    sum_eps3_symm_eq_zero (fun a b ↦ ∑ r : Fin 3, sd3 b (sd3 a (sd3 j (h r r))))
      (fun a b ↦ Finset.sum_congr rfl fun r _ ↦ sd3_comm b a _) i
  have t2 : (∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • ∑ r : Fin 3,
      sd3 m (sd3 j (sd3 r (h k r)))) =
      -∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, eps3 i k l • sd3 j (sd3 k (sd3 m (h l m))) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [eps3_swap_snd_trd i l k, neg_smul, sd3_comm k j]
  have t4 : (∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (slap3 (h k j))) =
      -∑ k : Fin 3, ∑ l : Fin 3, eps3 i k l • sd3 k (slap3 (h l j)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [eps3_swap_snd_trd i l k, neg_smul]
  rw [t1, t2, t3, t4, zero_add, sub_zero, sub_neg_eq_add]

/-- Action of `stage2BracketOp (-μ)` on `-kEomRhs z` equals `(canonicalHamGrad μ z).h`. -/
theorem stage2BracketOp_neg_kEomRhs (μ : ℝ) (z : PhasePoint) (i j : Fin 3) :
    stage2BracketOp (-μ) (fun a b ↦ -kEomRhs z a b) i j = (canonicalHamGrad μ z).h i j := by
  have hdecomp : ∀ a b : Fin 3, -kEomRhs z a b = (1 / 2 : ℝ) • sd3 a (sd3 b z.h00) +
      (ricci3 z.h a b - (1 / 4 : ℝ) • eta3 a b • ricciScalar3 z.h) := fun a b ↦ by
    ext x; simp only [kEomRhs_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  simp_rw [hdecomp]; rw [stage2BracketOp_add_fn, stage2BracketOp_half_hess]
  let u : Fin 3 → Fin 3 → 𝓢(Space3, ℝ) :=
    fun a b ↦ ricci3 z.h a b - (1 / 4 : ℝ) • eta3 a b • ricciScalar3 z.h
  have htr : symTensorTrace3 u = (1 / 4 : ℝ) • ricciScalar3 z.h := by
    simp only [u, symTensorTrace3_def, Finset.sum_sub_distrib, trace_ricci3_eq_ricciScalar3,
      ← Finset.smul_sum]
    have h3 : (∑ i : Fin 3, eta3 i i • ricciScalar3 z.h) = (3 : ℝ) • ricciScalar3 z.h := by
      rw [← Finset.sum_smul]; simp
    rw [h3]; ext x; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
  have htu : tensorCurlSym u i j = tensorCurlSym (ricci3 z.h) i j := by
    dsimp only [u]
    rw [tensorCurlSym_sub, tensorCurlSym_smul, tensorCurlSym_eta3_smul, smul_zero, sub_zero]
  have hcurl : (-(2 / μ)) • tensorCurlSym u i j =
      (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (eps3 i k l • sd3 j (sd3 k (sd3 m (z.h l m))) +
          eps3 j k l • sd3 i (sd3 k (sd3 m (z.h l m)))) -
      (1 / μ) • ∑ k : Fin 3, ∑ l : Fin 3,
        (eps3 i k l • sd3 k (slap3 (z.h l j)) + eps3 j k l • sd3 k (slap3 (z.h l i))) := by
    have hsplit : (2 : ℝ) • tensorCurlSym (ricci3 z.h) i j =
        (2 : ℝ) • ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (ricci3 z.h k j) +
        (2 : ℝ) • ∑ k : Fin 3, ∑ m : Fin 3, eps3 j k m • sd3 m (ricci3 z.h k i) := by
      rw [tensorCurlSym_def]; simp_rw [Finset.sum_add_distrib, smul_add]
    rw [htu, show (-(2 / μ)) • tensorCurlSym (ricci3 z.h) i j =
        -(1 / μ) • ((2 : ℝ) • tensorCurlSym (ricci3 z.h) i j) by
      rw [smul_smul]; congr 1; ring, hsplit, curl_ricci3_slice z.h i j,
      curl_ricci3_slice z.h j i]
    ext x
    simp only [smul_apply, neg_apply, smul_eq_mul, add_apply, sub_apply, sum_apply,
      Finset.sum_add_distrib]
    ring
  have hsc : (1 / -μ) • (2 : ℝ) • tensorCurlSym u i j = -(2 / μ) • tensorCurlSym u i j := by
    rw [smul_smul]; congr 1; ring
  rw [stage2BracketOp_def (-μ) u i j, tensorTracePart_def, htr, hsc, hcurl, canonicalHamGrad_def]
  dsimp only [u]
  ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

/-- Action of `stage2BracketOp (-μ)` on `kEomRhs z` equals `piEomRhs μ z`. -/
theorem stage2BracketOp_kEomRhs (μ : ℝ) (z : PhasePoint) (i j : Fin 3) :
    stage2BracketOp (-μ) (kEomRhs z) i j = piEomRhs μ z i j := by
  have h1 : stage2BracketOp (-μ) (kEomRhs z) i j =
      -stage2BracketOp (-μ) (fun a b ↦ -kEomRhs z a b) i j := by
    rw [stage2BracketOp_neg_fn]; simp
  rw [h1, stage2BracketOp_neg_kEomRhs, piEomRhs_eq_neg_canonicalHamGrad_h]

private lemma halfStage2Term_zero {μ : ℝ} {k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hk : ∀ i j, sym3 k i j = 0) : HalfStage2Term μ k h 0 :=
  (halfStage2Term_iff ..).mpr (Or.inl ⟨hk, rfl⟩)

private lemma halfStage2Term_h_zero {μ : ℝ} {k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hh : ∀ i j, sym3 h i j = 0) : HalfStage2Term μ k h 0 :=
  (halfStage2Term_iff ..).mpr (Or.inr ⟨0, fun _ _ ↦ rfl, fun i j ↦ by
    have hz : stage2BracketOp (-μ) 0 i j = 0 := by
      ext x
      simp [stage2BracketOp_apply, tensorTracePart_apply, symTensorTrace3_apply,
        tensorCurlSym_apply]
    rw [hz, hh i j], by simp⟩)

private lemma halfStage2Term_sol {μ : ℝ} {k h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} {t : ℝ}
    (u : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (hu : ∀ i j, u i j = u j i)
    (heq : ∀ i j, stage2BracketOp (-μ) u i j = sym3 h i j)
    (ht : t = ∑ i, ∑ j, ip3 (sym3 k i j) (u i j)) : HalfStage2Term μ k h t :=
  (halfStage2Term_iff ..).mpr (Or.inr ⟨u, hu, heq, ht⟩)

private lemma stage2BracketHolds_of_k_zero {μ : ℝ} {gf gg : PhasePoint}
    (hkf : ∀ i j, gf.K i j = 0) (hkg : ∀ i j, gg.K i j = 0) {v : ℝ}
    (hv : stage2BaseBracketGrad gf gg = v) : Stage2BracketHolds μ gf gg v := by
  rw [stage2BracketHolds_iff]
  exact ⟨0, 0, halfStage2Term_zero (fun i j ↦ by simp [sym3_def, hkg]),
    halfStage2Term_zero (fun i j ↦ by simp [sym3_def, hkf]), by simp [hv]⟩

private lemma stage2_pb_prim_zero_left {μ : ℝ} {gf z : PhasePoint} {dt : ℝ}
    {ω1 : 𝓢(Space3, ℝ)} {ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)} {ω9 : 𝓢(Space3, ℝ)}
    (hgfK : ∀ i j, gf.K i j = 0) (hb1 : stage2BaseBracketGrad gf (gradHam1 ω1) = 0)
    (hb2 : stage2BaseBracketGrad gf (gradHam2 ω2) = 0)
    (hb7 : stage2BaseBracketGrad gf (gradHam7 ω7) = 0)
    (hb9 : stage2BaseBracketGrad gf (gradHam9Full ω9) = 0)
    (v0 : ℝ) (h0 : Stage2BracketHolds μ gf (canonicalHamGrad μ z) v0) :
    stage2FundDiff gf μ z dt ω1 ω2 ω7 ω9 (v0 * dt) := by
  rw [stage2FundDiff_iff]
  exact ⟨v0, 0, 0, 0, 0, h0,
    stage2BracketHolds_of_k_zero hgfK (fun i j ↦ by simp [gradHam1_def]) hb1,
    stage2BracketHolds_of_k_zero hgfK (fun i j ↦ by simp [gradHam2_def]) hb2,
    stage2BracketHolds_of_k_zero hgfK (fun i j ↦ by simp [gradHam7_def]) hb7,
    stage2BracketHolds_of_k_zero hgfK
      (fun i j ↦ by simp [gradHam9Full_def, gradHam6_def, gradHam4_def]) hb9, by ring⟩

/-- Characteristic equation `CE1`: `dh_{00} = dω^1_{00}` (`\eqref{CE1}`). -/
theorem stage2_ce1 (μ : ℝ) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearH00 φ) μ z dt ω1 ω2 ω7 ω9 (ip3 φ ω1) := by
  have hk0 : ∀ i j, (gradSmearH00 φ).K i j = 0 := fun _ _ ↦ by simp [gradSmearH00_def]
  have hh0 : ∀ i j, sym3 (gradSmearH00 φ).h i j = 0 := fun _ _ ↦ by
    simp [gradSmearH00_def, sym3_def]
  rw [stage2FundDiff_iff]
  refine ⟨0, ip3 φ ω1, 0, 0, 0, ?_,
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam1_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH00_def, gradHam1_def]),
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam2_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH00_def, gradHam2_def]),
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam7_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH00_def, gradHam7_def]),
    stage2BracketHolds_of_k_zero hk0
      (fun _ _ ↦ by simp [gradHam9Full_def, gradHam6_def, gradHam4_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH00_def, gradHam9Full_def, gradHam6_def,
        gradHam4_def]), by ring⟩
  rw [stage2BracketHolds_iff]
  exact ⟨0, 0, halfStage2Term_h_zero hh0,
    halfStage2Term_zero (fun _ _ ↦ by simp [sym3_def, hk0]),
    by simp [stage2BaseBracketGrad_def, gradSmearH00_def, canonicalHamGrad_def]⟩

/-- Characteristic equation `CE2`: `dh_{0a} = (1/2) dω^2_{0a}` (`\eqref{CE2}`). -/
theorem stage2_ce2 (μ : ℝ) (a : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearH0 a φ) μ z dt ω1 ω2 ω7 ω9 ((1 / 2 : ℝ) * ip3 φ (ω2 a)) := by
  have hk0 : ∀ i j, (gradSmearH0 a φ).K i j = 0 := fun _ _ ↦ by simp [gradSmearH0_def]
  have hh0 : ∀ i j, sym3 (gradSmearH0 a φ).h i j = 0 := fun _ _ ↦ by
    simp [gradSmearH0_def, sym3_def]
  have hb2 : stage2BaseBracketGrad (gradSmearH0 a φ) (gradHam2 ω2) =
      (1 / 2 : ℝ) * ip3 φ (ω2 a) := by
    have hsum : (∑ i : Fin 3, eta3 i a * ip3 φ (ω2 i)) = ip3 φ (ω2 a) :=
      sum_eta3_mul_right a fun i ↦ ip3 φ (ω2 i)
    simp [stage2BaseBracketGrad_def, gradSmearH0_def, gradHam2_def, ip3_smul_left, hsum]
  rw [stage2FundDiff_iff]
  refine ⟨0, 0, (1 / 2 : ℝ) * ip3 φ (ω2 a), 0, 0, ?_,
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam1_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH0_def, gradHam1_def]),
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam2_def]) hb2,
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam7_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH0_def, gradHam7_def]),
    stage2BracketHolds_of_k_zero hk0
      (fun _ _ ↦ by simp [gradHam9Full_def, gradHam6_def, gradHam4_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH0_def, gradHam9Full_def, gradHam6_def,
        gradHam4_def]), by ring⟩
  rw [stage2BracketHolds_iff]
  exact ⟨0, 0, halfStage2Term_h_zero hh0,
    halfStage2Term_zero (fun _ _ ↦ by simp [sym3_def, hk0]),
    by simp [stage2BaseBracketGrad_def, gradSmearH0_def, canonicalHamGrad_def]⟩

private lemma base_h_gradHam7 (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (ω7 : Fin 3 → 𝓢(Space3, ℝ)) :
    stage2BaseBracketGrad (gradSmearH a b φ) (gradHam7 ω7) =
      -(1 / 2 : ℝ) * ip3 φ (sd3 b (ω7 a) + sd3 a (ω7 b)) := by
  have hneg : ∀ u v, sym3 (fun i j ↦ -sym3 (fun c d ↦ sd3 d (ω7 c)) i j) u v =
      -sym3 (fun c d ↦ sd3 d (ω7 c)) u v := fun u v ↦ by
    change sym3 (-sym3 (fun c d ↦ sd3 d (ω7 c))) u v = _; rw [sym3_neg, sym3_sym3]
  simp only [stage2BaseBracketGrad_def, gradSmearH_def, gradHam7_def, Pi.zero_apply,
    ip3_zero_right, sub_self, Finset.sum_const_zero, mul_zero, zero_add, add_zero, sym3_zero,
    sub_zero, sym3_symKron3, hneg, ip3_neg_right, Finset.sum_neg_distrib]
  rw [sum_ip3_symKron3_symm a b φ (sym3_symm _), sym3_def, ip3_smul_right, ip3_add_right]; ring

private lemma base_h_canonicalHamGrad (μ : ℝ) (a b : Fin 3) (φ : 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z) :
    stage2BaseBracketGrad (gradSmearH a b φ) (canonicalHamGrad μ z) =
      ip3 φ ((2 : ℝ) • z.K a b + sd3 a (z.h0 b) + sd3 b (z.h0 a)) := by
  have hcSymm := (isSymmPhase_iff _).mp (isSymmPhase_canonicalHamGrad μ hz)
  have hpi_sym : ∀ i j, ((2 : ℝ) • z.K i j + sd3 i (z.h0 j) + sd3 j (z.h0 i)) =
      ((2 : ℝ) • z.K j i + sd3 j (z.h0 i) + sd3 i (z.h0 j)) := fun i j ↦ by
    have h := hcSymm.2.2.2.1 i j; simp only [canonicalHamGrad_def] at h; exact h
  have hp : sym3 (canonicalHamGrad μ z).pi =
      fun i j ↦ (2 : ℝ) • z.K i j + sd3 i (z.h0 j) + sd3 j (z.h0 i) := by
    ext i j x; rw [sym3_eq_self hcSymm.2.2.2.1]; simp [canonicalHamGrad_def]
  rw [stage2BaseBracketGrad_def, gradSmearH_def, hp]
  dsimp only
  simp only [Pi.zero_apply, ip3_zero_left, sub_self, Finset.sum_const_zero, mul_zero, zero_add,
    add_zero, sym3_zero, sym3_symKron3, sub_zero]
  exact sum_ip3_symKron3_symm a b φ hpi_sym

/-- Characteristic equation `CE3` on the constraint surface `H₈ = 0`:
`dh_{ab} = [2 K_{ab} + ∂_a h_{0b} + ∂_b h_{0a}] dt - (1/2)(∂_b dω^7_{0a} + ∂_a dω^7_{0b})`
(`\eqref{CE3}`). -/
theorem stage2_ce3_on_shell (μ : ℝ) (a b : Fin 3) (φ : 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z)
    (h8 : ∀ i j : Fin 3, z.pi i j = stage2BracketOp (-μ) z.K i j)
    (dt : ℝ) (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearH a b φ) μ z dt ω1 ω2 ω7 ω9
      (ip3 φ ((2 : ℝ) • z.K a b + sd3 a (z.h0 b) + sd3 b (z.h0 a)) * dt -
        (1 / 2 : ℝ) * ip3 φ (sd3 b (ω7 a) + sd3 a (ω7 b))) := by
  have hk0 : ∀ i j, (gradSmearH a b φ).K i j = 0 := fun _ _ ↦ by simp [gradSmearH_def]
  have hK0 : ∀ i j, (canonicalHamGrad μ z).K i j = 0 := fun i j ↦ by
    simp [canonicalHamGrad_def, h8 i j]
  rw [stage2FundDiff_iff]
  refine ⟨ip3 φ ((2 : ℝ) • z.K a b + sd3 a (z.h0 b) + sd3 b (z.h0 a)), 0, 0,
    -(1 / 2 : ℝ) * ip3 φ (sd3 b (ω7 a) + sd3 a (ω7 b)), 0, ?_,
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam1_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH_def, gradHam1_def]),
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam2_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH_def, gradHam2_def]),
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam7_def]) (base_h_gradHam7 a b φ ω7),
    stage2BracketHolds_of_k_zero hk0
      (fun _ _ ↦ by simp [gradHam9Full_def, gradHam6_def, gradHam4_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearH_def, gradHam9Full_def, gradHam6_def,
        gradHam4_def]), by ring⟩
  rw [stage2BracketHolds_iff]
  exact ⟨0, 0, halfStage2Term_zero (fun i j ↦ by simp [sym3_def, hK0]),
    halfStage2Term_zero (fun i j ↦ by simp [sym3_def, hk0]),
    by simp [base_h_canonicalHamGrad μ a b φ hz]⟩

/-- Characteristic equation `CE4`: `dπ^{00} = -R_{ij}{}^{ij} dt` (`\eqref{CE4}`). -/
theorem stage2_ce4 (μ : ℝ) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearPi00 φ) μ z dt ω1 ω2 ω7 ω9 (ip3 φ (-ricciScalar3 z.h) * dt) := by
  have hk0 : ∀ i j, (gradSmearPi00 φ).K i j = 0 := fun _ _ ↦ by simp [gradSmearPi00_def]
  have hh0 : ∀ i j, sym3 (gradSmearPi00 φ).h i j = 0 := fun _ _ ↦ by
    simp [gradSmearPi00_def, sym3_def]
  refine stage2_pb_prim_zero_left hk0
    (by simp [stage2BaseBracketGrad_def, gradSmearPi00_def, gradHam1_def])
    (by simp [stage2BaseBracketGrad_def, gradSmearPi00_def, gradHam2_def])
    (by simp [stage2BaseBracketGrad_def, gradSmearPi00_def, gradHam7_def])
    (by simp [stage2BaseBracketGrad_def, gradSmearPi00_def, gradHam9Full_def, gradHam6_def,
      gradHam4_def])
    (ip3 φ (-ricciScalar3 z.h)) ?_
  rw [stage2BracketHolds_iff]
  exact ⟨0, 0, halfStage2Term_h_zero hh0,
    halfStage2Term_zero (fun _ _ ↦ by simp [sym3_def, hk0]),
    by simp [stage2BaseBracketGrad_def, gradSmearPi00_def, canonicalHamGrad_def, ip3_neg_right]⟩

/-- Characteristic equation `CE5` (repaired): `dπ^{0a} = ∑ j, ∂_j π^{aj} dt`
(correcting the printed `1/2` in `\eqref{CE5}`). -/
theorem stage2_ce5 (μ : ℝ) (a : Fin 3) (φ : 𝓢(Space3, ℝ)) {z : PhasePoint} (hz : IsSymmPhase z)
    (dt : ℝ) (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearPi0 a φ) μ z dt ω1 ω2 ω7 ω9
      (ip3 φ (∑ j : Fin 3, sd3 j (z.pi a j)) * dt) := by
  have hzsym := (isSymmPhase_iff z).mp hz
  have hk0 : ∀ i j, (gradSmearPi0 a φ).K i j = 0 := fun _ _ ↦ by simp [gradSmearPi0_def]
  have hh0 : ∀ i j, sym3 (gradSmearPi0 a φ).h i j = 0 := fun _ _ ↦ by
    simp [gradSmearPi0_def, sym3_def]
  have hbase : stage2BaseBracketGrad (gradSmearPi0 a φ) (canonicalHamGrad μ z) =
      ip3 φ (∑ j : Fin 3, sd3 j (z.pi a j)) := by
    have hsum : (∑ i : Fin 3, eta3 i a * ip3 φ ((-2 : ℝ) • ∑ j, sd3 j (z.pi j i))) =
        ip3 φ ((-2 : ℝ) • ∑ j, sd3 j (z.pi a j)) := by
      rw [sum_eta3_mul_right a fun i ↦ ip3 φ ((-2 : ℝ) • ∑ j, sd3 j (z.pi j i))]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [hzsym.2.2.2.1 j a]
    simp only [stage2BaseBracketGrad_def, gradSmearPi0_def, canonicalHamGrad_def, Pi.zero_apply,
      ip3_zero_left, ip3_zero_right, sub_self, sym3_zero, Finset.sum_const_zero,
      add_zero, zero_add, zero_sub, Finset.sum_neg_distrib, ip3_smul_left]
    rw [hsum, ip3_smul_right]; ring
  refine stage2_pb_prim_zero_left hk0
    (by simp [stage2BaseBracketGrad_def, gradSmearPi0_def, gradHam1_def])
    (by simp [stage2BaseBracketGrad_def, gradSmearPi0_def, gradHam2_def])
    (by simp [stage2BaseBracketGrad_def, gradSmearPi0_def, gradHam7_def])
    (by simp [stage2BaseBracketGrad_def, gradSmearPi0_def, gradHam9Full_def, gradHam6_def,
      gradHam4_def])
    (ip3 φ (∑ j : Fin 3, sd3 j (z.pi a j))) ?_
  rw [stage2BracketHolds_iff]
  exact ⟨0, 0, halfStage2Term_h_zero hh0,
    halfStage2Term_zero (fun _ _ ↦ by simp [sym3_def, hk0]), by simp [hbase]⟩

/-- Characteristic equation `CE6` (repaired):
`dπ^{ab} = piEomRhs μ z a b dt + (∂_a ∂_b - η_{ab} ∇²) dω^9`
(correcting `-η^{ab} R_{kl}^{kl}` to `+η^{ab} R_{kl}^{kl}` off-shell in `\eqref{CE6}`). -/
theorem stage2_ce6 (μ : ℝ) (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) {z : PhasePoint} (hz : IsSymmPhase z)
    (dt : ℝ) (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearPi a b φ) μ z dt ω1 ω2 ω7 ω9
      (ip3 φ (piEomRhs μ z a b) * dt + ip3 φ (sd3 a (sd3 b ω9) - eta3 a b • slap3 ω9)) := by
  have hcSymm := (isSymmPhase_iff _).mp (isSymmPhase_canonicalHamGrad μ hz)
  have hk0 : ∀ i j, (gradSmearPi a b φ).K i j = 0 := fun _ _ ↦ by simp [gradSmearPi_def]
  have hh0 : ∀ i j, sym3 (gradSmearPi a b φ).h i j = 0 := fun _ _ ↦ by
    simp [gradSmearPi_def, sym3_def]
  have hbase0 : stage2BaseBracketGrad (gradSmearPi a b φ) (canonicalHamGrad μ z) =
      ip3 φ (piEomRhs μ z a b) := by
    simp only [stage2BaseBracketGrad_def, gradSmearPi_def, Pi.zero_apply, ip3_zero_left, sub_self,
      sym3_zero, Finset.sum_const_zero, mul_zero, zero_add, add_zero, sym3_symKron3, zero_sub,
      Finset.sum_neg_distrib]
    simp_rw [sym3_eq_self hcSymm.1]
    rw [sum_ip3_symKron3_symm a b φ hcSymm.1, piEomRhs_eq_neg_canonicalHamGrad_h, ip3_neg_right]
  have hbase9 : stage2BaseBracketGrad (gradSmearPi a b φ) (gradHam9Full ω9) =
      ip3 φ (sd3 a (sd3 b ω9) - eta3 a b • slap3 ω9) := by
    simp only [stage2BaseBracketGrad_def, gradSmearPi_def, gradHam9Full_def, gradHam6_def,
      gradHam4_def, Pi.zero_apply, PhasePoint.add_h00, PhasePoint.add_h0, PhasePoint.add_h,
      PhasePoint.add_pi00, PhasePoint.add_pi0, PhasePoint.add_pi, ip3_zero_left, sub_self,
      sym3_zero, Finset.sum_const_zero, mul_zero, zero_add, add_zero, sym3_symKron3, zero_sub,
      Finset.sum_neg_distrib]
    have hsym9 : ∀ u v, sym3 (fun i j ↦ eta3 i j • slap3 ω9 - sd3 i (sd3 j ω9)) u v =
        eta3 u v • slap3 ω9 - sd3 u (sd3 v ω9) :=
      sym3_eq_self fun u v ↦ by simp [eta3_symm u v, sd3_comm u v]
    simp_rw [hsym9]
    rw [sum_ip3_symKron3_symm a b φ (fun u v ↦ by simp [eta3_symm u v, sd3_comm u v]),
      ← ip3_neg_right, neg_sub]
  rw [stage2FundDiff_iff]
  refine ⟨ip3 φ (piEomRhs μ z a b), 0, 0, 0, ip3 φ (sd3 a (sd3 b ω9) - eta3 a b • slap3 ω9),
    ?_,
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam1_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearPi_def, gradHam1_def]),
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam2_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearPi_def, gradHam2_def]),
    stage2BracketHolds_of_k_zero hk0 (fun _ _ ↦ by simp [gradHam7_def])
      (by simp [stage2BaseBracketGrad_def, gradSmearPi_def, gradHam7_def]),
    stage2BracketHolds_of_k_zero hk0
      (fun _ _ ↦ by simp [gradHam9Full_def, gradHam6_def, gradHam4_def]) hbase9, by ring⟩
  rw [stage2BracketHolds_iff]
  exact ⟨0, 0, halfStage2Term_h_zero hh0,
    halfStage2Term_zero (fun _ _ ↦ by simp [sym3_def, hk0]), by simp [hbase0]⟩

/-- Characteristic equation `CE7`:
`dK_{ab} = [-(1/2) ∂_a ∂_b h_{00} - R_{ab} + (1/4) η_{ab} R_{kl}{}^{kl}] dt + (1/2) ∂_a ∂_b dω^9`
(`\eqref{CE7}`). -/
theorem stage2_ce7 (μ : ℝ) (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) {z : PhasePoint} (hz : IsSymmPhase z)
    (dt : ℝ) (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearK a b φ) μ z dt ω1 ω2 ω7 ω9
      (ip3 φ (kEomRhs z a b) * dt + (1 / 2 : ℝ) * ip3 φ (sd3 a (sd3 b ω9))) := by
  have hcSymm := (isSymmPhase_iff _).mp (isSymmPhase_canonicalHamGrad μ hz)
  let u0 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ) := fun i j ↦ -kEomRhs z i j
  have hu0 : ∀ i j, u0 i j = u0 j i := fun i j ↦ by simp [u0, kEomRhs_symm hz i j]
  have heq0 : ∀ i j, stage2BracketOp (-μ) u0 i j = sym3 (canonicalHamGrad μ z).h i j :=
    fun i j ↦ by rw [sym3_eq_self hcSymm.1]; exact stage2BracketOp_neg_kEomRhs μ z i j
  let u9 : Fin 3 → Fin 3 → 𝓢(Space3, ℝ) := fun i j ↦ -((1 / 2 : ℝ) • sd3 i (sd3 j ω9))
  have hu9 : ∀ i j, u9 i j = u9 j i := fun i j ↦ by simp [u9, sd3_comm i j]
  have heq9 : ∀ i j, stage2BracketOp (-μ) u9 i j = sym3 (gradHam9Full ω9).h i j := fun i j ↦ by
    dsimp only [u9]
    rw [stage2BracketOp_neg_fn, stage2BracketOp_half_hess, sym3_eq_self (fun c d ↦ by
      simp [gradHam9Full_def, gradHam6_def, gradHam4_def, eta3_symm c d, sd3_comm c d])]
    ext x; simp [gradHam9Full_def, gradHam6_def, gradHam4_def]
  have hK0 : ∀ i j, sym3 (gradSmearK a b φ).h i j = 0 := fun _ _ ↦ by
    simp [gradSmearK_def, sym3_def]
  have ht20 : (∑ i, ∑ j, ip3 (sym3 (gradSmearK a b φ).K i j) (u0 i j)) =
      -ip3 φ (kEomRhs z a b) := by
    rw [show sym3 (gradSmearK a b φ).K = symKron3 a b φ by ext i j x; simp [gradSmearK_def]]
    rw [sum_ip3_symKron3_symm a b φ hu0]; simp [u0, ip3_neg_right]
  have ht29 : (∑ i, ∑ j, ip3 (sym3 (gradSmearK a b φ).K i j) (u9 i j)) =
      -(1 / 2 : ℝ) * ip3 φ (sd3 a (sd3 b ω9)) := by
    rw [show sym3 (gradSmearK a b φ).K = symKron3 a b φ by ext i j x; simp [gradSmearK_def]]
    rw [sum_ip3_symKron3_symm a b φ hu9]; simp [u9, ip3_neg_right, ip3_smul_right]
  rw [stage2FundDiff_iff]
  refine ⟨ip3 φ (kEomRhs z a b), 0, 0, 0, (1 / 2 : ℝ) * ip3 φ (sd3 a (sd3 b ω9)), ?_, ?_, ?_, ?_,
    ?_, by ring⟩
  · rw [stage2BracketHolds_iff]
    exact ⟨0, -ip3 φ (kEomRhs z a b), halfStage2Term_h_zero hK0,
      halfStage2Term_sol u0 hu0 heq0 ht20.symm,
      by simp [stage2BaseBracketGrad_def, gradSmearK_def]⟩
  · rw [stage2BracketHolds_iff]
    exact ⟨0, 0, halfStage2Term_h_zero hK0,
      halfStage2Term_h_zero (fun _ _ ↦ by simp [gradHam1_def, sym3_def]),
      by simp [stage2BaseBracketGrad_def, gradSmearK_def, gradHam1_def]⟩
  · rw [stage2BracketHolds_iff]
    exact ⟨0, 0, halfStage2Term_h_zero hK0,
      halfStage2Term_h_zero (fun _ _ ↦ by simp [gradHam2_def, sym3_def]),
      by simp [stage2BaseBracketGrad_def, gradSmearK_def, gradHam2_def]⟩
  · rw [stage2BracketHolds_iff]
    exact ⟨0, 0, halfStage2Term_h_zero hK0,
      halfStage2Term_h_zero (fun _ _ ↦ by simp [gradHam7_def, sym3_def]),
      by simp [stage2BaseBracketGrad_def, gradSmearK_def, gradHam7_def]⟩
  · rw [stage2BracketHolds_iff]
    exact ⟨0, -(1 / 2 : ℝ) * ip3 φ (sd3 a (sd3 b ω9)), halfStage2Term_h_zero hK0,
      halfStage2Term_sol u9 hu9 heq9 ht29.symm, by simp [stage2BaseBracketGrad_def, gradSmearK_def]⟩

/-- Characteristic equation `CE8`: `dP^{ab} = 0` (`\eqref{CE8}`). -/
theorem stage2_ce8 (μ : ℝ) (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint) (dt : ℝ)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearP a b φ) μ z dt ω1 ω2 ω7 ω9 0 := by
  have hk0 : ∀ i j, (gradSmearP a b φ).K i j = 0 := fun _ _ ↦ by simp [gradSmearP_def]
  have hh0 : ∀ i j, sym3 (gradSmearP a b φ).h i j = 0 := fun _ _ ↦ by
    simp [gradSmearP_def, sym3_def]
  simpa using stage2_pb_prim_zero_left hk0
    (by simp [stage2BaseBracketGrad_def, gradSmearP_def, gradHam1_def])
    (by simp [stage2BaseBracketGrad_def, gradSmearP_def, gradHam2_def])
    (by simp [stage2BaseBracketGrad_def, gradSmearP_def, gradHam7_def])
    (by simp [stage2BaseBracketGrad_def, gradSmearP_def, gradHam9Full_def, gradHam6_def,
      gradHam4_def])
    0 (by
      rw [stage2BracketHolds_iff]
      exact ⟨0, 0, halfStage2Term_h_zero hh0,
        halfStage2Term_zero (fun _ _ ↦ by simp [sym3_def, hk0]),
        by simp [stage2BaseBracketGrad_def, gradSmearP_def, canonicalHamGrad_def]⟩)

/-- Time-evolution specialization (`dt = 1`, zero gauge parameters) for `\dot{h}_{ab}`,
`\dot{π}^{ab}`, and `\dot{K}_{ab}` matching eqs. (50)-(52). -/
theorem stage2_time_evolution_eoms (μ : ℝ) (a b : Fin 3) (φ : 𝓢(Space3, ℝ))
    {z : PhasePoint} (hz : IsSymmPhase z)
    (h8 : ∀ i j : Fin 3, z.pi i j = stage2BracketOp (-μ) z.K i j) :
    stage2FundDiff (gradSmearH a b φ) μ z 1 0 0 0 0
      (ip3 φ ((2 : ℝ) • z.K a b + sd3 a (z.h0 b) + sd3 b (z.h0 a))) ∧
    stage2FundDiff (gradSmearPi a b φ) μ z 1 0 0 0 0 (ip3 φ (piEomRhs μ z a b)) ∧
    stage2FundDiff (gradSmearK a b φ) μ z 1 0 0 0 0 (ip3 φ (kEomRhs z a b)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using stage2_ce3_on_shell μ a b φ hz h8 1 0 0 0 0
  · simpa using stage2_ce6 μ a b φ hz 1 0 0 0 0
  · simpa using stage2_ce7 μ a b φ hz 1 0 0 0 0

end CharacteristicEquations

section PhysicalDegreesOfFreedom

/-- Canonical upper-triangular index set labeling the `6` independent symmetric `3 × 3`
components `h_{ij}, π^{ij}` per spatial point. -/
abbrev SymIdx3 : Type := {p : Fin 3 × Fin 3 // p.1 ≤ p.2}

/-- Canonical disjoint-union index set labeling the `8` involutive Hamiltonians
`(H₁^{00}, H₂^{0i}, H₇^{0i}, H₉)` per spatial point. -/
abbrev InvolutiveHamIdx : Type := Fin 1 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 1

/-- Submodule of symmetric `3 × 3` real matrices
`{M : Fin 3 → Fin 3 → ℝ | ∀ i j, M i j = M j i}`. -/
def symMat3Submodule : Submodule ℝ (Fin 3 → Fin 3 → ℝ) where
  carrier := {M | ∀ i j, M i j = M j i}
  zero_mem' _ _ := rfl
  add_mem' hM hN i j := by simp [hM i j, hN i j]
  smul_mem' c _ hM i j := by simp [hM i j]

/-- Linear isomorphism identifying `symMat3Submodule` with `SymIdx3 → ℝ`. -/
def symMat3LinearEquiv : symMat3Submodule ≃ₗ[ℝ] (SymIdx3 → ℝ) where
  toFun M p := M.1 p.1.1 p.1.2
  invFun v := ⟨fun i j ↦ if hij : i ≤ j then v ⟨(i, j), hij⟩ else
    v ⟨(j, i), le_of_not_ge hij⟩, fun i j ↦ by
      by_cases hij : i ≤ j
      · by_cases hji : j ≤ i
        · have heq : i = j := le_antisymm hij hji; subst heq; simp
        · simp [hij, hji]
      · simp [hij, le_of_not_ge hij]⟩
  left_inv M := by
    ext i j
    by_cases hij : i ≤ j
    · simp [hij]
    · simp [hij, M.2 j i]
  right_inv v := by ext p; simp [p.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension of the space of symmetric `3 × 3` matrices is `Fintype.card SymIdx3 = 6`. -/
theorem card_symIdx3 : Fintype.card SymIdx3 = 6 := by decide

/-- Number of independent involutive Hamiltonians `(H₁^{00}, H₂^{0i}, H₇^{0i}, H₉)` is `8`. -/
theorem card_involutiveHamIdx : Fintype.card InvolutiveHamIdx = 8 := by decide

/-- Phase-space physical degree-of-freedom count `DOF = (1/2) * [2 * 6 - 8] = 2`. -/
theorem physicalDOFCount :
    ((2 * Fintype.card SymIdx3 : ℤ) - Fintype.card InvolutiveHamIdx) / 2 = 2 ∧
      (1 / 2 : ℝ) * (2 * Fintype.card SymIdx3 - Fintype.card InvolutiveHamIdx) = 2 := by
  rw [card_symIdx3, card_involutiveHamIdx]; norm_num

end PhysicalDegreesOfFreedom

end

end Papers.arxiv_2301_00787

end
