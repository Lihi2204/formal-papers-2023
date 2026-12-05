module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.DescentLemmas

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexample to Unrepaired $B$-Step Cost Descent in Lemma 6

Constructs a 512-agent strongly convex quadratic feedback optimization problem with $B = 2$,
$C = 0$, and a Sylvester--Hadamard cross-coupling satisfying Assumptions 1, 2, 3, and 5 on which
the unrepaired $B$-step cost-descent inequality of `Lemmas/Lemma6.tex:4-9` (`arXiv:2312.00646v1`)
fails strictly for every admissible stepsize $\gamma_0 < \gamma_{\max,0}$.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Counterexample to Unrepaired Lemma 6 (`Lemmas/Lemma6.tex:4-9`, `arXiv:2312.00646v1`) -/

section Lemma6Counterexample

private def hadSign : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | r + 1, i, j =>
    if i < 2 ^ r then if j < 2 ^ r then hadSign r i j else hadSign r i (j - 2 ^ r)
    else if j < 2 ^ r then hadSign r (i - 2 ^ r) j else -hadSign r (i - 2 ^ r) (j - 2 ^ r)

private lemma hadSign_sq (r i j : ℕ) : hadSign r i j ^ 2 = 1 := by
  induction r generalizing i j with
  | zero => simp [hadSign]
  | succ r ih => dsimp only [hadSign]; split_ifs <;> simp [ih]

private lemma hadSign_symm (r i j : ℕ) : hadSign r i j = hadSign r j i := by
  induction r generalizing i j with
  | zero => rfl
  | succ r ih => dsimp only [hadSign]; split_ifs <;> simp [ih]

private lemma hadSign_orth (r : ℕ) {i j : ℕ} (hi : i < 2 ^ r) (hj : j < 2 ^ r) :
    ∑ k ∈ Finset.range (2 ^ r), hadSign r i k * hadSign r k j =
      if i = j then (2 : ℝ) ^ r else 0 := by
  induction r generalizing i j with
  | zero => simp [hadSign, show i = 0 by omega, show j = 0 by omega]
  | succ r ih =>
    rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ, mul_two], Finset.sum_range_add]
    have step (f₁ f₂ : ℕ → ℝ)
        (h1 : ∀ k < 2 ^ r, hadSign (r + 1) i k * hadSign (r + 1) k j = f₁ k)
        (h2 : ∀ k < 2 ^ r, hadSign (r + 1) i (2 ^ r + k) * hadSign (r + 1) (2 ^ r + k) j = f₂ k) :
        (∑ k ∈ Finset.range (2 ^ r), hadSign (r + 1) i k * hadSign (r + 1) k j) +
          ∑ k ∈ Finset.range (2 ^ r),
            hadSign (r + 1) i (2 ^ r + k) * hadSign (r + 1) (2 ^ r + k) j =
          (∑ k ∈ Finset.range (2 ^ r), f₁ k) + ∑ k ∈ Finset.range (2 ^ r), f₂ k := by
      congr 1
      · exact Finset.sum_congr rfl fun k hk ↦ h1 k (Finset.mem_range.mp hk)
      · exact Finset.sum_congr rfl fun k hk ↦ h2 k (Finset.mem_range.mp hk)
    by_cases hi' : i < 2 ^ r <;> by_cases hj' : j < 2 ^ r
    · rw [step (fun k ↦ hadSign r i k * hadSign r k j) (fun k ↦ hadSign r i k * hadSign r k j)
        (fun k hk ↦ by simp [hadSign, hi', hj', hk])
        (fun k _ ↦ by simp [hadSign, hi', hj', show ¬2 ^ r + k < 2 ^ r by omega]), ih hi' hj']
      split_ifs <;> [simp [pow_succ, mul_two]; ring]
    · rw [step (fun k ↦ hadSign r i k * hadSign r k (j - 2 ^ r))
        (fun k ↦ -(hadSign r i k * hadSign r k (j - 2 ^ r)))
        (fun k hk ↦ by simp [hadSign, hi', hj', hk])
        (fun k _ ↦ by simp [hadSign, hi', hj', show ¬2 ^ r + k < 2 ^ r by omega]),
        Finset.sum_neg_distrib, add_neg_cancel, ite_eq_right_iff.mpr fun h ↦ by omega]
    · rw [step (fun k ↦ hadSign r (i - 2 ^ r) k * hadSign r k j)
        (fun k ↦ -(hadSign r (i - 2 ^ r) k * hadSign r k j))
        (fun k hk ↦ by simp [hadSign, hi', hj', hk])
        (fun k _ ↦ by simp [hadSign, hi', hj', show ¬2 ^ r + k < 2 ^ r by omega]),
        Finset.sum_neg_distrib, add_neg_cancel, ite_eq_right_iff.mpr fun h ↦ by omega]
    · rw [step (fun k ↦ hadSign r (i - 2 ^ r) k * hadSign r k (j - 2 ^ r))
        (fun k ↦ hadSign r (i - 2 ^ r) k * hadSign r k (j - 2 ^ r))
        (fun k hk ↦ by simp [hadSign, hi', hj', hk])
        (fun k _ ↦ by simp [hadSign, hi', hj', show ¬2 ^ r + k < 2 ^ r by omega]),
        ih (by omega) (by omega)]
      by_cases hij : i = j
      · subst hij; simp [pow_succ, mul_two]
      · simp [hij, show i - 2 ^ r ≠ j - 2 ^ r by omega]

private lemma hadSign_zero (r j : ℕ) : hadSign r 0 j = 1 := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    have h0 : 0 < 2 ^ r := Nat.two_pow_pos r
    simp only [hadSign, h0, ↓reduceIte]; split_ifs <;> exact ih _

private lemma hadSign_sum_ne (r : ℕ) {i : ℕ} (hi0 : i ≠ 0) (hi : i < 2 ^ r) :
    ∑ j ∈ Finset.range (2 ^ r), hadSign r i j = 0 := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ, mul_two], Finset.sum_range_add]
    by_cases hi' : i < 2 ^ r
    · have h1 : ∀ j ∈ Finset.range (2 ^ r), hadSign (r + 1) i j = hadSign r i j :=
        fun j hj ↦ by simp [hadSign, hi', Finset.mem_range.mp hj]
      have h2 : ∀ j ∈ Finset.range (2 ^ r), hadSign (r + 1) i (2 ^ r + j) = hadSign r i j :=
        fun j _ ↦ by simp [hadSign, hi', show ¬ 2 ^ r + j < 2 ^ r by omega]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ih hi0 hi', add_zero]
    · have h1 : ∀ j ∈ Finset.range (2 ^ r), hadSign (r + 1) i j = hadSign r (i - 2 ^ r) j :=
        fun j hj ↦ by simp [hadSign, hi', Finset.mem_range.mp hj]
      have h2 : ∀ j ∈ Finset.range (2 ^ r),
          hadSign (r + 1) i (2 ^ r + j) = -hadSign r (i - 2 ^ r) j :=
        fun j _ ↦ by simp [hadSign, hi', show ¬ 2 ^ r + j < 2 ^ r by omega]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib, add_neg_cancel]

private abbrev ceDim : Fin 512 → ℕ := fun _ ↦ 1
private def ceLeft (j : Fin 256) : Fin 512 := ⟨j.1, by omega⟩
private def ceRight (i : Fin 256) : Fin 512 := ⟨256 + i.1, by omega⟩

private lemma sum_fin512_eq (f : Fin 512 → ℝ) :
    ∑ k : Fin 512, f k = (∑ j : Fin 256, f (ceLeft j)) + ∑ i : Fin 256, f (ceRight i) := by
  rw [← (finCongr (show 256 + 256 = 512 by rfl)).sum_comp f, Fin.sum_univ_add]
  congr 1

private lemma hadSign8_parseval (u : Fin 256 → ℝ) :
    ∑ i : Fin 256, (∑ j : Fin 256, hadSign 8 i.1 j.1 * u j) ^ 2 =
      256 * ∑ j : Fin 256, u j ^ 2 := by
  have hexp : ∀ i : Fin 256, (∑ j : Fin 256, hadSign 8 i.1 j.1 * u j) ^ 2 =
      ∑ j₁ : Fin 256, ∑ j₂ : Fin 256,
        u j₁ * u j₂ * (hadSign 8 j₁.1 i.1 * hadSign 8 i.1 j₂.1) :=
    fun i ↦ by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [hadSign_symm 8 j₁.1 i.1]; ring
  calc ∑ i : Fin 256, (∑ j : Fin 256, hadSign 8 i.1 j.1 * u j) ^ 2
      = ∑ j₁ : Fin 256, ∑ j₂ : Fin 256, u j₁ * u j₂ *
          ∑ i : Fin 256, hadSign 8 j₁.1 i.1 * hadSign 8 i.1 j₂.1 := by
        simp_rw [hexp]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ by rw [Finset.mul_sum]
    _ = ∑ j₁ : Fin 256, ∑ j₂ : Fin 256, u j₁ * u j₂ * (if j₁ = j₂ then (256 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
        have hsum := Fin.sum_univ_eq_sum_range (fun i ↦ hadSign 8 j₁.1 i * hadSign 8 i j₂.1) 256
        have horth : ∑ i ∈ Finset.range 256, hadSign 8 j₁.1 i * hadSign 8 i j₂.1 =
            if j₁.1 = j₂.1 then (256 : ℝ) else 0 := by
          simpa [show (2 : ℝ) ^ 8 = 256 by norm_num] using hadSign_orth 8 j₁.2 j₂.2
        rw [hsum, horth]; simp [Fin.ext_iff]
    _ = 256 * ∑ j : Fin 256, u j ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        simp [Finset.sum_ite_eq, sq]; ring

private noncomputable def ceCrossLM : InputSpace ceDim →ₗ[ℝ] InputSpace ceDim where
  toFun x := WithLp.toLp 2 fun k : Fin 512 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
    if k.1 < 256 then (1 / 32 : ℝ) * ∑ i : Fin 256, hadSign 8 i.1 k.1 * x (ceRight i) 0
    else (1 / 32 : ℝ) * ∑ j : Fin 256, hadSign 8 (k.1 - 256) j.1 * x (ceLeft j) 0
  map_add' x y := PiLp.ext fun k ↦ PiLp.ext fun m ↦ by
    fin_cases m; simp only [PiLp.add_apply]
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := PiLp.ext fun k ↦ PiLp.ext fun m ↦ by
    fin_cases m; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> (simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma ceCrossLM_norm_sq (x : InputSpace ceDim) :
    ‖ceCrossLM x‖ ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
  have hL : ∀ j : Fin 256, ‖ceCrossLM x (ceLeft j)‖ ^ 2 =
      (1 / 1024 : ℝ) * (∑ i : Fin 256, hadSign 8 i.1 j.1 * x (ceRight i) 0) ^ 2 := fun j ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    simp only [ceCrossLM, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ceLeft, j.2,
      ↓reduceIte, mul_pow]
    ring
  have hR : ∀ i : Fin 256, ‖ceCrossLM x (ceRight i)‖ ^ 2 =
      (1 / 1024 : ℝ) * (∑ j : Fin 256, hadSign 8 i.1 j.1 * x (ceLeft j) 0) ^ 2 := fun i ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    simp only [ceCrossLM, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ceRight,
      show ¬256 + i.1 < 256 by omega, ↓reduceIte, add_tsub_cancel_left, mul_pow]
    ring
  have h1 : ‖ceCrossLM x‖ ^ 2 =
      (1 / 1024 : ℝ) *
        (∑ j : Fin 256, (∑ i : Fin 256, hadSign 8 i.1 j.1 * x (ceRight i) 0) ^ 2 +
          ∑ i : Fin 256, (∑ j : Fin 256, hadSign 8 i.1 j.1 * x (ceLeft j) 0) ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace ceDim), sum_fin512_eq]
    simp_rw [hL, hR, ← Finset.mul_sum]; ring
  have hS1 : ∑ j : Fin 256, (∑ i : Fin 256, hadSign 8 i.1 j.1 * x (ceRight i) 0) ^ 2 =
      256 * ∑ i : Fin 256, x (ceRight i) 0 ^ 2 := by
    simpa [hadSign_symm 8] using hadSign8_parseval (fun i ↦ x (ceRight i) 0)
  have hS2 := hadSign8_parseval (fun j ↦ x (ceLeft j) 0)
  have hxnorm : ‖x‖ ^ 2 =
      (∑ j : Fin 256, x (ceLeft j) 0 ^ 2) + ∑ i : Fin 256, x (ceRight i) 0 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace ceDim), sum_fin512_eq]
    simp [PiLp.norm_sq_eq_of_L2]
  rw [h1, hS1, hS2, hxnorm]; ring

private noncomputable def ceCrossLin : InputSpace ceDim →L[ℝ] InputSpace ceDim :=
  ceCrossLM.mkContinuous (1 / 2) fun x ↦
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [ceCrossLM_norm_sq x, mul_pow]; norm_num)

private lemma ceCrossLin_inner (x z : InputSpace ceDim) :
    ⟪ceCrossLin x, z⟫_ℝ = (1 / 32 : ℝ) * ∑ i : Fin 256, ∑ j : Fin 256,
      hadSign 8 i.1 j.1 *
        (x (ceRight i) 0 * z (ceLeft j) 0 + x (ceLeft j) 0 * z (ceRight i) 0) := by
  rw [PiLp.inner_apply, sum_fin512_eq]
  have hL : ∀ j : Fin 256, ⟪ceCrossLin x (ceLeft j), z (ceLeft j)⟫_ℝ =
      (1 / 32 : ℝ) * ∑ i : Fin 256, hadSign 8 i.1 j.1 * (x (ceRight i) 0 * z (ceLeft j) 0) :=
    fun j ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      change z (ceLeft j) 0 * (ceCrossLM x (ceLeft j) 0) = _
      simp only [ceCrossLM, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ceLeft, j.2,
        ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hR : ∀ i : Fin 256, ⟪ceCrossLin x (ceRight i), z (ceRight i)⟫_ℝ =
      (1 / 32 : ℝ) * ∑ j : Fin 256, hadSign 8 i.1 j.1 * (x (ceLeft j) 0 * z (ceRight i) 0) :=
    fun i ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      change z (ceRight i) 0 * (ceCrossLM x (ceRight i) 0) = _
      simp only [ceCrossLM, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ceRight,
        show ¬256 + i.1 < 256 by omega, ↓reduceIte, add_tsub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  simp_rw [hL, hR, ← Finset.mul_sum, ← mul_add]
  rw [Finset.sum_comm (f := fun j i ↦ hadSign 8 i.1 j.1 * (x (ceRight i) 0 * z (ceLeft j) 0))]
  simp only [mul_add, Finset.sum_add_distrib]

private lemma hadSign8_ones_sum (i : Fin 256) :
    (∑ j : Fin 256, hadSign 8 i.1 j.1 * (if hadSign 8 i.1 j.1 < 0 then (0 : ℝ) else 1)) =
      if i.1 = 0 then 256 else 128 := by
  have hterm : ∀ j : Fin 256,
      hadSign 8 i.1 j.1 * (if hadSign 8 i.1 j.1 < 0 then (0 : ℝ) else 1) =
        (hadSign 8 i.1 j.1 + 1) / 2 := fun j ↦ by
    rcases sq_eq_one_iff.mp (hadSign_sq 8 i.1 j.1) with h | h <;> rw [h] <;> norm_num
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (hadSign 8 i.1) 256]
  by_cases hi : i.1 = 0
  · simp [hi, hadSign_zero]
  · have h0 : ∑ j ∈ Finset.range 256, hadSign 8 i.1 j = 0 := hadSign_sum_ne 8 hi i.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, h0]; norm_num

private lemma intervalBox_props (B : ℝ) :
    let xBox : Set (EuclideanSpace ℝ (Fin 1)) := {u | -B ≤ u 0 ∧ u 0 ≤ B}
    IsCompact xBox ∧ TauCeti.IsConvexPolyhedron xBox := by
  intro xBox
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  have hc : IsCompact xBox := by
    rw [show xBox = emb '' Icc (-B) B by
      ext u; exact ⟨fun hu ↦ ⟨u 0, hu, PiLp.ext fun j ↦ by fin_cases j; rfl⟩,
        fun ⟨_, hr, hru⟩ ↦ hru ▸ hr⟩]
    exact isCompact_Icc.image
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id))
  have hp : TauCeti.IsConvexPolyhedron xBox := by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ ↦ ℝ) 0
    let a0 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := ContinuousAffineMap.mk
      { toFun := fun u ↦ -u 0 - B, linear := (-p0).toLinearMap,
        map_vadd' := fun _ _ ↦ by simp [p0]; ring } ((-p0).continuous.sub continuous_const)
    let a1 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := ContinuousAffineMap.mk
      { toFun := fun u ↦ u 0 - B, linear := p0.toLinearMap,
        map_vadd' := fun _ _ ↦ by simp [p0]; ring } (p0.continuous.sub continuous_const)
    rw [show xBox = {u | a0 u ≤ 0} ∩ {u | a1 u ≤ 0} by
      ext u; change (-B ≤ u 0 ∧ u 0 ≤ B) ↔ (-u 0 - B ≤ 0 ∧ u 0 - B ≤ 0); constructor <;>
        intro h <;> constructor <;> linarith]
    exact (TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _)
  exact ⟨hc, hp⟩

private lemma constTimeVar_of_stationary {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    {P : FeedbackProblem N nBlock mBlock} (hf : ∀ ℓ x, P.f ℓ x = P.f 0 x)
    (hg : ∀ ℓ y, P.g ℓ y = P.g 0 y) (ht : ∀ ℓ, P.t ℓ = ℓ) :
    P.HasBoundedTimeVariationInf 1 1 (fun _ ↦ 1) := by
  rw [P.hasBoundedTimeVariationInf_def]
  refine ⟨one_pos, one_pos, fun _ ↦ one_pos, fun ℓ ↦ ?_⟩
  have hred : P.reducedObj (ℓ + 1) = P.reducedObj ℓ :=
    funext fun x ↦ by rw [P.reducedObj_def, P.reducedObj_def, hf (ℓ + 1), hf ℓ, hg (ℓ + 1), hg ℓ]
  have hxStar : P.xStar (ℓ + 1) = P.xStar ℓ := by rw [P.xStar_def, P.xStar_def, hred]
  have htdiff : |P.t (ℓ + 1) - P.t ℓ| = 1 := by simp [ht]
  refine ⟨by simp [hxStar], fun x _ y _ ↦ ?_, by simp [htdiff]⟩
  rw [P.obj_def, P.obj_def, hf (ℓ + 1), hf ℓ, hg (ℓ + 1), hg ℓ]; simp [htdiff]

private lemma gammaMaxZero_pos_of_pos {N B : ℕ} {nBlock mBlock : Fin N → ℕ}
    {P : FeedbackProblem N nBlock mBlock} {p : ℝ}
    (hConv : P.HasConvexObjectives 0 p) (hC : P.HasPolyhedralConstraints) {γ : ℕ → ℝ}
    (hD : 0 < P.DAt B γ 0) (hB : 0 < B) : 0 < P.gammaMaxZero p B γ := by
  have hLx := P.Lx_pos hConv hC le_rfl; have hLy := P.Ly_pos hConv hC le_rfl
  have hLt := P.Lt_pos hConv hC le_rfl; have hLJ := P.LJ_pos hConv hC le_rfl
  have hlam := P.errBoundLam_pos hConv hC le_rfl; have hdiam := P.diam_xSet_pos hC
  have hN : (0 : ℝ) < N := by exact_mod_cast (P.hasPolyhedralConstraints_def.mp hC).1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hm : (0 : ℝ) < totalOutputDim mBlock := by exact_mod_cast P.totalOutputDim_pos hC
  have hE : 0 < P.EAt B 0 := by rw [P.EAt_def, EConst_def]; positivity
  have hF : 0 < P.FAt p B 0 := by rw [P.FAt_def, FConst_def]; positivity
  have hG : 0 < P.GAt p B 0 := by rw [P.GAt_def, GConst_def]; positivity
  have hc : 0 < P.cAt p B γ 0 := by rw [P.cAt_def, cConst_def]; positivity
  have ha0 : 0 < P.aZeroAt p B γ := by
    rw [P.aZeroAt_def, aZero_def]; exact lt_max_of_lt_left (by positivity)
  have hb0 : 0 < P.bZeroAt p B γ := by rw [P.bZeroAt_def, bZero_def]; positivity
  set Bcoef := P.aZeroAt p B γ / P.bZeroAt p B γ + 2 * P.EAt B 0 + P.DAt B γ 0 * P.cAt p B γ 0
  have hBcoef : 0 < Bcoef := by positivity
  have hsqrt : Real.sqrt (Bcoef ^ 2 - 4 * P.DAt B γ 0 * P.EAt B 0 * P.cAt p B γ 0) < Bcoef := by
    rw [Real.sqrt_lt' hBcoef]
    exact sub_lt_self _ (by positivity)
  rw [P.gammaMaxZero_def, gammaMax_def]
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min
    (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (div_pos (sub_pos.mpr hsqrt) (by positivity)) (by norm_num)))))))

/-- **Counterexample to unrepaired Lemma 6** (`Lemmas/Lemma6.tex:4-9`, `arXiv:2312.00646v1`). -/
theorem lemma6_unrepaired_counterexample :
    ∃ (P : FeedbackProblem 512 (fun _ ↦ 1) (fun _ ↦ 1)) (sched : AsyncSchedule 512),
      P.HasConvexObjectivesInf (1 / 4) ∧ P.HasPolyhedralConstraints ∧
      P.HasBoundedTimeVariationInf 1 1 (fun _ ↦ 1) ∧ IsPartiallyAsynchronous sched 2 ∧
      (∀ γ : ℕ → ℝ, P.gammaMaxZero (1 / 4) 2 γ < 1 / 5) ∧
      (∀ γ : ℕ → ℝ, 0 < γ 0 → γ 0 ≤ 1 / 5 → 0 < P.gammaMaxZero (1 / 4) 2 γ) ∧
      ∃ x₀ ∈ P.xSet, ∀ (epochOf : ℕ → ℕ) (γ : ℕ → ℝ),
        epochOf 0 = 0 → epochOf 1 = 0 → 0 < γ 0 →
        (γ 0 ≤ 1 / 5 ∨ γ 0 < P.gammaMaxZero (1 / 4) 2 γ) →
        -(P.DAt 2 γ 0 / γ 0) * betaMetric P epochOf γ sched x₀ 2 2 +
            P.EAt 2 0 * betaMetric P epochOf γ sched x₀ 2 0 <
          P.obj 0 (trueX P epochOf γ sched x₀ 2) (trueY P epochOf γ sched x₀ 2) -
            P.obj 0 (trueX P epochOf γ sched x₀ 0) (trueY P epochOf γ sched x₀ 0) := by
  let onesVec : InputSpace ceDim := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let fFun : InputSpace ceDim → ℝ := fun x ↦
    (3 / 8 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ⟪ceCrossLin x, x⟫_ℝ - ⟪onesVec, x⟫_ℝ
  let gFun : OutputSpace ceDim → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let xBox : Set (EuclideanSpace ℝ (Fin 1)) := {u | -2 ≤ u 0 ∧ u 0 ≤ 2}
  let P : FeedbackProblem 512 ceDim ceDim :=
    { f := fun _ ↦ fFun, g := fun _ ↦ gFun, C := 0, xBlock := fun _ ↦ xBox, t := fun ℓ ↦ (ℓ : ℝ) }
  let sched : AsyncSchedule 512 :=
    { compSet := fun k ↦ if k.1 < 256 then {t | Even t} else {t | Odd t}
      measSet := fun _ ↦ Set.univ
      tau := fun a b k ↦
        if k = 1 ∧ 256 ≤ a.1 ∧ b.1 < 256 ∧ hadSign 8 (a.1 - 256) b.1 < 0 then 0 else k
      mu := fun _ _ k ↦ k - 1
      tau_self := fun _ _ ↦ by split_ifs with h <;> [omega; rfl]
      mu_self_zero := fun _ ↦ rfl, mu_self_succ := fun _ _ ↦ by simp }
  have hf_cd : ContDiff ℝ 2 fFun :=
    ((contDiff_const.mul (ContDiff.norm_sq ℝ contDiff_id)).sub
      (contDiff_const.mul (ContDiff.inner ℝ ceCrossLin.contDiff contDiff_id))).sub
      (ContDiff.inner ℝ contDiff_const contDiff_id)
  have hf_grad : ∀ x, gradient fFun x = (3 / 4 : ℝ) • x - ceCrossLin x - onesVec := fun x ↦ by
    have h1 : HasFDerivAt (fun z : InputSpace ceDim ↦ (3 / 8 : ℝ) * ‖z‖ ^ 2)
        (InnerProductSpace.toDual ℝ (InputSpace ceDim) ((3 / 4 : ℝ) • x)) x :=
      (hasGradientAt_iff_hasFDerivAt.mp
        (TauCeti.hasGradientAt_mul_norm_sq_add
          (E := InputSpace ceDim) (3 / 4) 0 x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by ring)
    have h2 := (ceCrossLin.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    have h3 := (hasFDerivAt_const onesVec x).inner ℝ (hasFDerivAt_id x)
    have htot : HasFDerivAt fFun
        (InnerProductSpace.toDual ℝ (InputSpace ceDim) ((3 / 4 : ℝ) • x - ceCrossLin x - onesVec))
        x := by
      refine ((h1.sub h2).sub h3).congr_fderiv ?_
      ext v
      have hsym : ⟪ceCrossLin v, x⟫_ℝ = ⟪ceCrossLin x, v⟫_ℝ := by
        rw [ceCrossLin_inner, ceCrossLin_inner]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
      simp only [sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
        InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, inner_sub_left,
        real_inner_smul_left, id_eq, inner_zero_left, hsym]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr htot).gradient
  have hf_sc : StrongConvexOn univ (1 / 4) fFun := by
    rw [strongConvexOn_iff_convex]
    let q : InputSpace ceDim → ℝ :=
      fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ⟪ceCrossLin x, x⟫_ℝ
    have hq_nn : ∀ d, 0 ≤ q d := fun d ↦ by
      have h1 : ⟪ceCrossLin d, d⟫_ℝ ≤ ‖ceCrossLin d‖ * ‖d‖ := real_inner_le_norm _ _
      have h3 : ‖ceCrossLin d‖ ≤ (1 / 2 : ℝ) * ‖d‖ := le_of_pow_le_pow_left₀ two_ne_zero
        (by positivity) (by rw [mul_pow]; exact (ceCrossLM_norm_sq d).le.trans_eq (by ring))
      dsimp only [q]; nlinarith [norm_nonneg d]
    have hq_conv : ConvexOn ℝ univ q := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hb' : b = 1 - a := by linarith
      subst hb'
      have hnx : ‖a • x + (1 - a) • y‖ ^ 2 =
          a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - a * (1 - a) * ‖x - y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right]; ring
      have hsym : ⟪ceCrossLin y, x⟫_ℝ = ⟪ceCrossLin x, y⟫_ℝ := by
        rw [ceCrossLin_inner, ceCrossLin_inner]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
      have hix : ⟪ceCrossLin (a • x + (1 - a) • y), a • x + (1 - a) • y⟫_ℝ =
          a * ⟪ceCrossLin x, x⟫_ℝ + (1 - a) * ⟪ceCrossLin y, y⟫_ℝ -
            a * (1 - a) * ⟪ceCrossLin (x - y), x - y⟫_ℝ := by
        simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsym]; ring
      have hsub : a * q x + (1 - a) * q y - q (a • x + (1 - a) • y) =
          a * (1 - a) * q (x - y) := by dsimp only [q]; rw [hnx, hix]; ring
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (hq_nn (x - y))]⟩
    have hlin_conv : ConvexOn ℝ univ (fun x : InputSpace ceDim ↦ -⟪onesVec, x⟫_ℝ) :=
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
        simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]; linarith⟩
    exact (show (fun x ↦ fFun x - (1 / 4 : ℝ) / 2 * ‖x‖ ^ 2) = fun x ↦ q x + (-⟪onesVec, x⟫_ℝ) from
      funext fun x ↦ by dsimp only [fFun, q]; ring) ▸ hq_conv.add hlin_conv
  have hg_cd : ContDiff ℝ 2 gFun := contDiff_const.mul (ContDiff.norm_sq ℝ contDiff_id)
  have hg_sc : StrongConvexOn univ (1 / 4) gFun :=
    (show StrongConvexOn univ 1 gFun by
      rw [strongConvexOn_iff_convex]
      simpa [gFun, sub_self] using
        convexOn_const (0 : ℝ) (convex_univ (E := OutputSpace ceDim))).mono
      (by norm_num)
  have hConvInf : P.HasConvexObjectivesInf (1 / 4) :=
    (P.hasConvexObjectivesInf_def (1 / 4)).mpr ⟨by norm_num, fun _ ↦ ⟨hf_cd, hg_cd, hf_sc, hg_sc⟩⟩
  have hConv := hConvInf.toFinite 0
  obtain ⟨hxBox_comp, hxBox_poly⟩ := intervalBox_props 2
  have hx0_mem : (0 : InputSpace ceDim) ∈ P.xSet := by
    rw [P.mem_xSet_iff]; intro _; change -2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 2; norm_num
  have h1_mem : onesVec ∈ P.xSet := by
    rw [P.mem_xSet_iff]; intro _; change -2 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 2; norm_num
  have hC : P.HasPolyhedralConstraints := by
    rw [P.hasPolyhedralConstraints_def]
    refine ⟨by norm_num, fun _ ↦ Nat.one_pos, fun _ ↦ Nat.one_pos,
      fun _ ↦ ⟨⟨0, by change -2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 2; norm_num⟩, hxBox_comp, hxBox_poly⟩,
      0, hx0_mem, onesVec, h1_mem, fun h01 ↦ by
        have := congr_arg (fun v : InputSpace ceDim ↦ (v 0) 0) h01; simp [onesVec] at this⟩
  have hTime := constTimeVar_of_stationary (P := P) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  have hAsync : IsPartiallyAsynchronous sched 2 := by
    rw [isPartiallyAsynchronous_def]
    refine ⟨by decide, fun i k ↦ ?_,
      fun _ k ↦ ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, trivial⟩,
      fun a b k ↦ ?_, fun _ _ k ↦ ⟨by dsimp [sched]; omega, by dsimp [sched]; omega⟩⟩
    · by_cases hi : i.1 < 256 <;> rcases Nat.even_or_odd k with hk | hk
      · exact ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simp [sched, hi, hk]⟩
      · exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp [sched, hi, hk.add_one]⟩
      · exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp [sched, hi, hk.add_one]⟩
      · exact ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simp [sched, hi, hk]⟩
    · dsimp only [sched]; split_ifs <;> omega
  have hLx_le : P.Lx 0 ≤ 5 / 4 := by
    rw [P.Lx_def]; refine csSup_le ((P.nonempty_xSet hC).image _) ?_
    rintro _ ⟨x, _, rfl⟩
    have hgrad_eq : gradient (P.f 0) = fun z ↦ (3 / 4 : ℝ) • z - ceCrossLin z - onesVec :=
      funext hf_grad
    have hfd : HasFDerivAt (gradient (P.f 0))
        ((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ _ - ceCrossLin) x := by
      rw [hgrad_eq]
      exact (((hasFDerivAt_id x).const_smul (3 / 4 : ℝ)).sub ceCrossLin.hasFDerivAt).sub_const
        onesVec
    dsimp only; rw [hfd.fderiv]
    have h1 : ‖(3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (InputSpace ceDim)‖ ≤ 3 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
    have h2 : ‖ceCrossLin‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le ceCrossLM (by norm_num) _
    exact (norm_sub_le _ _).trans (by linarith)
  have hgmax_lt : ∀ γ : ℕ → ℝ, P.gammaMaxZero (1 / 4) 2 γ < 1 / 5 := fun γ ↦ by
    rw [P.gammaMaxZero_def, gammaMax_def]; refine (min_le_left _ _).trans_lt ?_
    have hLx_lb := P.p_le_Lx hConv hC le_rfl
    rw [show ‖P.C‖ = 0 by simp [P]]; norm_num at hLx_lb ⊢
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hgmax_pos : ∀ γ : ℕ → ℝ, 0 < γ 0 → γ 0 ≤ 1 / 5 → 0 < P.gammaMaxZero (1 / 4) 2 γ :=
    fun γ _ _ ↦ gammaMaxZero_pos_of_pos hConv hC (by
      rw [P.DAt_def, DConst_def, show ‖P.C‖ = 0 by simp [P]]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        add_zero, Nat.cast_ofNat]; nlinarith [hLx_le]) (by decide)
  refine ⟨P, sched, hConvInf, hC, hTime, hAsync, hgmax_lt, hgmax_pos, 0, hx0_mem, ?_⟩
  intro epochOf γ he0 he1 hγ0 hγ_case
  have hγ5 : γ 0 ≤ 1 / 5 := hγ_case.elim id fun h ↦ (h.trans (hgmax_lt γ)).le
  set g : ℝ := γ 0
  have hproj_id : ∀ u : ℝ, -2 ≤ u → u ≤ 2 →
      Optimization.metricProj xBox (WithLp.toLp 2 fun _ : Fin 1 ↦ u) =
        WithLp.toLp 2 fun _ : Fin 1 ↦ u := fun _ h1 h2 ↦ Optimization.metricProj_eq_self ⟨h1, h2⟩
  have hx1_eval : ∀ k : Fin 512,
      trueX P epochOf γ sched 0 1 k 0 = if k.1 < 256 then g else 0 := fun k ↦ by
    rw [trueX_succ_apply]; by_cases hk : k.1 < 256
    · rw [ite_eq_left (by simp [sched, hk]), P.localUpdateMap_def, he0]
      have hon0 : onboardX P epochOf γ sched 0 k 0 = 0 := PiLp.ext fun _ ↦ by simp [onboardX_def]
      have hgrad0 : P.blockFeedbackGrad 0 k (onboardX P epochOf γ sched 0 k 0)
          (onboardY P epochOf γ sched 0 k 0) = WithLp.toLp 2 fun _ : Fin 1 ↦ -1 := by
        rw [hon0, ← P.feedbackGrad_apply, P.feedbackGrad_def]
        simp only [P, map_zero, zero_apply, add_zero,
          show gradient fFun 0 = -onesVec by simp [hf_grad]]
        ext m; fin_cases m; simp [onesVec]
      rw [hgrad0, hon0]
      have hin : (0 : InputSpace ceDim) k - g • WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) =
          WithLp.toLp 2 fun _ : Fin 1 ↦ g := by ext m; fin_cases m; simp
      rw [hin, hproj_id g (by linarith) (by linarith), ite_eq_left hk]
    · rw [ite_eq_right (by simp [sched, hk]), ite_eq_right hk]; simp
  have hx2_eval : ∀ k : Fin 512, trueX P epochOf γ sched 0 2 k 0 =
      if k.1 < 256 then g else if k.1 = 256 then g * (1 + 8 * g) else g * (1 + 4 * g) :=
    fun k ↦ by
      rw [trueX_succ_apply]; by_cases hk : k.1 < 256
      · rw [ite_eq_right (by simp [sched, hk]), hx1_eval k, ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_left (by simp [sched, hk]), P.localUpdateMap_def, he1]
        let i : Fin 256 := ⟨k.1 - 256, by omega⟩
        have honX : ∀ j : Fin 256, onboardX P epochOf γ sched 0 k 1 (ceLeft j) 0 =
            if hadSign 8 i.1 j.1 < 0 then 0 else g := fun j ↦ by
          rw [onboardX_apply_of_le P epochOf γ sched 0 (by dsimp [sched]; split_ifs <;> omega)]
          have hk256 : 256 ≤ k.1 := by omega
          have hj256 : (ceLeft j).1 < 256 := j.2
          dsimp only [sched]
          by_cases hs : hadSign 8 i.1 j.1 < 0
          · rw [ite_eq_left (show 1 = 1 ∧ 256 ≤ k.1 ∧ (ceLeft j).1 < 256 ∧
                hadSign 8 (k.1 - 256) (ceLeft j).1 < 0 from ⟨rfl, hk256, hj256, hs⟩),
              ite_eq_left hs]
            simp
          · rw [ite_eq_right (fun h ↦ hs h.2.2.2), ite_eq_right hs, hx1_eval (ceLeft j),
              ite_eq_left hj256]
        have honX_self : onboardX P epochOf γ sched 0 k 1 k 0 = 0 := by
          rw [onboardX_self, hx1_eval k, ite_eq_right hk]
        have hcross_val : (ceCrossLin (onboardX P epochOf γ sched 0 k 1)) k 0 =
            if i.1 = 0 then 8 * g else 4 * g := by
          change (if k.1 < 256 then _ else _) = _; rw [ite_eq_right hk]
          have hsum : ∑ j : Fin 256, hadSign 8 i.1 j.1 *
              onboardX P epochOf γ sched 0 k 1 (ceLeft j) 0 =
              g * (if i.1 = 0 then 256 else 128) := by
            rw [← hadSign8_ones_sum i, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [honX j]; split_ifs <;> ring
          change (1 / 32 : ℝ) * ∑ j : Fin 256,
            hadSign 8 i.1 j.1 * onboardX P epochOf γ sched 0 k 1 (ceLeft j) 0 = _
          rw [hsum]; split_ifs <;> ring
        have hgrad1 : (P.blockFeedbackGrad 0 k (onboardX P epochOf γ sched 0 k 1)
            (onboardY P epochOf γ sched 0 k 1)) 0 = -(1 + if i.1 = 0 then 8 * g else 4 * g) := by
          rw [← P.feedbackGrad_apply, P.feedbackGrad_def]
          simp only [P, map_zero, zero_apply, add_zero, hf_grad]
          change (3 / 4 : ℝ) * onboardX P epochOf γ sched 0 k 1 k 0 -
            (ceCrossLin (onboardX P epochOf γ sched 0 k 1)) k 0 - onesVec k 0 = _
          rw [honX_self, hcross_val, show onesVec k 0 = 1 by rfl]; ring
        have hin : onboardX P epochOf γ sched 0 k 1 k -
            g • P.blockFeedbackGrad 0 k (onboardX P epochOf γ sched 0 k 1)
              (onboardY P epochOf γ sched 0 k 1) =
            WithLp.toLp 2 fun _ : Fin 1 ↦
              if k.1 = 256 then g * (1 + 8 * g) else g * (1 + 4 * g) := by
          ext m; fin_cases m
          change (onboardX P epochOf γ sched 0 k 1 k -
            g • P.blockFeedbackGrad 0 k (onboardX P epochOf γ sched 0 k 1)
              (onboardY P epochOf γ sched 0 k 1)) 0 = _
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, honX_self, hgrad1]
          have hi0 : i.1 = 0 ↔ k.1 = 256 := by dsimp [i]; omega
          by_cases hk256' : k.1 = 256
          · rw [ite_eq_left (hi0.mpr hk256'), ite_eq_left hk256']; ring
          · rw [ite_eq_right (mt hi0.mp hk256'), ite_eq_right hk256']; ring
        rw [hin, ite_eq_right hk]
        split_ifs <;> [rw [hproj_id _ (by nlinarith) (by nlinarith)];
          rw [hproj_id _ (by nlinarith) (by nlinarith)]]
  have hL_eval : ∀ j : Fin 256, trueX P epochOf γ sched 0 2 (ceLeft j) 0 = g := fun j ↦ by
    rw [hx2_eval (ceLeft j), ite_eq_left (show (ceLeft j).1 < 256 from j.2)]
  have hR_eval : ∀ i : Fin 256, trueX P epochOf γ sched 0 2 (ceRight i) 0 =
      if i = 0 then g * (1 + 8 * g) else g * (1 + 4 * g) := fun i ↦ by
    rw [hx2_eval (ceRight i), ite_eq_right (by simp [ceRight])]
    by_cases hi : i = 0
    · subst hi; simp [ceRight]
    · have hne : (ceRight i).1 ≠ 256 := by
        intro h; apply hi; ext; simp [ceRight] at h; omega
      rw [ite_eq_right hne, ite_eq_right hi]
  have hsum_R (a b : ℝ) (f : Fin 256 → ℝ) (hf : ∀ i : Fin 256, f i = if i = 0 then a else b) :
      ∑ i : Fin 256, f i = a + 255 * b := by
    simp_rw [hf]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 256)), ite_eq_left rfl]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin 256), (if x = 0 then a else b) = 255 * b := by
      rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        nsmul_eq_mul]; norm_num
    linarith
  have hnorm2 : ‖trueX P epochOf γ sched 0 2‖ ^ 2 = g ^ 2 * (512 + 2056 * g + 4144 * g ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace ceDim), sum_fin512_eq]
    have hL : ∑ j : Fin 256, ‖trueX P epochOf γ sched 0 2 (ceLeft j)‖ ^ 2 = 256 * g ^ 2 := by
      have h1 : ∀ j : Fin 256, ‖trueX P epochOf γ sched 0 2 (ceLeft j)‖ ^ 2 = g ^ 2 := fun j ↦ by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, hL_eval j]
      simp [h1]
    have hR := hsum_R ((g * (1 + 8 * g)) ^ 2) ((g * (1 + 4 * g)) ^ 2)
      (fun i ↦ ‖trueX P epochOf γ sched 0 2 (ceRight i)‖ ^ 2) fun i ↦ by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, hR_eval i]
        split_ifs <;> rfl
    rw [hL, hR]; ring
  have hcross2 : ⟪ceCrossLin (trueX P epochOf γ sched 0 2), trueX P epochOf γ sched 0 2⟫_ℝ =
      16 * g ^ 2 * (1 + 8 * g) := by
    rw [ceCrossLin_inner]
    have hin : ∀ i : Fin 256, ∑ j : Fin 256, hadSign 8 i.1 j.1 *
        (trueX P epochOf γ sched 0 2 (ceRight i) 0 * trueX P epochOf γ sched 0 2 (ceLeft j) 0 +
         trueX P epochOf γ sched 0 2 (ceLeft j) 0 * trueX P epochOf γ sched 0 2 (ceRight i) 0) =
        if i = 0 then 512 * g ^ 2 * (1 + 8 * g) else 0 := fun i ↦ by
      simp_rw [hL_eval, hR_eval]
      have hfactor : ∀ c : ℝ, ∑ j : Fin 256, hadSign 8 i.1 j.1 * (c * g + g * c) =
          (2 * c * g) * ∑ j ∈ Finset.range (2 ^ 8), hadSign 8 i.1 j := fun c ↦ by
        rw [show (2 ^ 8 : ℕ) = 256 from rfl, ← Fin.sum_univ_eq_sum_range (hadSign 8 i.1) 256,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      by_cases hi : i = 0
      · subst hi; simp [hadSign_zero]; ring
      · rw [ite_eq_right hi, ite_eq_right hi, hfactor,
          hadSign_sum_ne 8 (fun h ↦ hi (Fin.ext h)) i.2]; simp
    simp only [hin, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hlin2 : ⟪onesVec, trueX P epochOf γ sched 0 2⟫_ℝ = 512 * g + 1028 * g ^ 2 := by
    rw [PiLp.inner_apply, sum_fin512_eq]
    have hL : ∑ j : Fin 256, ⟪onesVec (ceLeft j), trueX P epochOf γ sched 0 2 (ceLeft j)⟫_ℝ =
        256 * g := by
      have : ∀ j : Fin 256, ⟪onesVec (ceLeft j), trueX P epochOf γ sched 0 2 (ceLeft j)⟫_ℝ = g :=
        fun j ↦ by
          rw [PiLp.inner_apply, Fin.sum_univ_one]
          change trueX P epochOf γ sched 0 2 (ceLeft j) 0 * 1 = g
          rw [hL_eval j, mul_one]
      simp [this]
    have hR := hsum_R (g * (1 + 8 * g)) (g * (1 + 4 * g))
      (fun i ↦ ⟪onesVec (ceRight i), trueX P epochOf γ sched 0 2 (ceRight i)⟫_ℝ) fun i ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        change trueX P epochOf γ sched 0 2 (ceRight i) 0 * 1 = _
        rw [hR_eval i, mul_one]
    rw [hL, hR]; ring
  have hobj_diff : P.obj 0 (trueX P epochOf γ sched 0 2) (trueY P epochOf γ sched 0 2) -
      P.obj 0 (trueX P epochOf γ sched 0 0) (trueY P epochOf γ sched 0 0) =
      -512 * g - 844 * g ^ 2 + 707 * g ^ 3 + 1554 * g ^ 4 := by
    have h0 : P.obj 0 (trueX P epochOf γ sched 0 0) (trueY P epochOf γ sched 0 0) = 0 := by
      rw [P.obj_def]; simp [P, trueY_def, fFun, gFun]
    have h2 : P.obj 0 (trueX P epochOf γ sched 0 2) (trueY P epochOf γ sched 0 2) =
        fFun (trueX P epochOf γ sched 0 2) := by
      rw [P.obj_def]; simp [P, trueY_def, gFun]
    rw [h2, h0, sub_zero]; dsimp only [fFun]; rw [hnorm2, hcross2, hlin2]; ring
  have hbeta2 : betaMetric P epochOf γ sched 0 2 2 = g ^ 2 * (512 + 2056 * g + 4144 * g ^ 2) := by
    have hsum : betaMetric P epochOf γ sched 0 2 2 =
        ‖stepX P epochOf γ sched 0 0‖ ^ 2 + ‖stepX P epochOf γ sched 0 1‖ ^ 2 := by
      have h02 := betaMetric_add_eq_sum P epochOf γ sched 0 2 0
      rwa [zero_add, show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide)] at h02
    have hs0 : ‖stepX P epochOf γ sched 0 0‖ ^ 2 = 256 * g ^ 2 := by
      rw [norm_stepX_sq_eq_sum, sum_fin512_eq]
      have hL : ∀ j : Fin 256, ‖stepX P epochOf γ sched 0 0 (ceLeft j)‖ ^ 2 = g ^ 2 := fun j ↦ by
        rw [stepX_def, PiLp.sub_apply, trueX_zero, PiLp.zero_apply, sub_zero,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        change (trueX P epochOf γ sched 0 1 (ceLeft j) 0) ^ 2 = g ^ 2
        rw [hx1_eval (ceLeft j), ite_eq_left (show (ceLeft j).1 < 256 from j.2)]
      have hR : ∀ i : Fin 256, ‖stepX P epochOf γ sched 0 0 (ceRight i)‖ ^ 2 = 0 := fun i ↦ by
        rw [stepX_def, PiLp.sub_apply, trueX_zero, PiLp.zero_apply, sub_zero,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        change (trueX P epochOf γ sched 0 1 (ceRight i) 0) ^ 2 = 0
        rw [hx1_eval (ceRight i), ite_eq_right (by simp [ceRight])]; norm_num
      simp [hL, hR]
    have hs1 : ‖stepX P epochOf γ sched 0 1‖ ^ 2 =
        ‖trueX P epochOf γ sched 0 2‖ ^ 2 - 256 * g ^ 2 := by
      rw [norm_stepX_sq_eq_sum, sum_fin512_eq]
      have hL : ∀ j : Fin 256, ‖stepX P epochOf γ sched 0 1 (ceLeft j)‖ ^ 2 = 0 := fun j ↦ by
        rw [stepX_def, PiLp.sub_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
          Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
        change (trueX P epochOf γ sched 0 2 (ceLeft j) 0 -
          trueX P epochOf γ sched 0 1 (ceLeft j) 0) ^ 2 = 0
        rw [hL_eval j, hx1_eval (ceLeft j), ite_eq_left (show (ceLeft j).1 < 256 from j.2),
          sub_self, zero_pow (by decide)]
      have hR : ∀ i : Fin 256, ‖stepX P epochOf γ sched 0 1 (ceRight i)‖ ^ 2 =
          ‖trueX P epochOf γ sched 0 2 (ceRight i)‖ ^ 2 := fun i ↦ by
        have hx10 : trueX P epochOf γ sched 0 1 (ceRight i) = 0 := PiLp.ext fun m ↦ by
          fin_cases m; exact (hx1_eval (ceRight i)).trans (ite_eq_right (by simp [ceRight]))
        rw [stepX_def, PiLp.sub_apply, hx10, sub_zero]
      have hL2 : ∀ j : Fin 256, ‖trueX P epochOf γ sched 0 2 (ceLeft j)‖ ^ 2 = g ^ 2 := fun j ↦ by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, hL_eval j]
      rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace ceDim), sum_fin512_eq]
      simp_rw [hL, hR, hL2]; simp
    rw [hsum, hs0, hs1, hnorm2]; ring
  have hD_le : -(P.DAt 2 γ 0 / γ 0) ≤ -(1 / g) + 15 / 8 := by
    rw [P.DAt_def, DConst_def, show ‖P.C‖ = 0 by simp [P]]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero, Nat.cast_ofNat]
    have heq : -((2 - g * ((1 + 2) * P.Lx 0)) / 2 / g) = -(1 / g) + (3 / 2) * P.Lx 0 := by
      field_simp [hγ0.ne']; ring
    change -((2 - g * ((1 + 2) * P.Lx 0)) / 2 / g) ≤ _; rw [heq]; linarith
  have hmult : -(P.DAt 2 γ 0 / g) * betaMetric P epochOf γ sched 0 2 2 ≤
      (-(1 / g) + 15 / 8) * betaMetric P epochOf γ sched 0 2 2 :=
    mul_le_mul_of_nonneg_right hD_le (betaMetric_nonneg P epochOf γ sched 0 2 2)
  have hrhs : (-(1 / g) + 15 / 8) * betaMetric P epochOf γ sched 0 2 2 =
      -512 * g - 1096 * g ^ 2 - 289 * g ^ 3 + 7770 * g ^ 4 := by
    rw [hbeta2]; field_simp [hγ0.ne']; ring
  have hgap : 0 < (-512 * g - 844 * g ^ 2 + 707 * g ^ 3 + 1554 * g ^ 4) -
      (-512 * g - 1096 * g ^ 2 - 289 * g ^ 3 + 7770 * g ^ 4) := by
    rw [show (-512 * g - 844 * g ^ 2 + 707 * g ^ 3 + 1554 * g ^ 4) -
        (-512 * g - 1096 * g ^ 2 - 289 * g ^ 3 + 7770 * g ^ 4) =
        g ^ 2 * (252 + 996 * g - 6216 * g ^ 2) by ring]
    exact mul_pos (sq_pos_of_pos hγ0) (by nlinarith [sq_nonneg g])
  rw [betaMetric_zero, mul_zero, add_zero, hobj_diff]; linarith

end Lemma6Counterexample

end Papers.arxiv_2312_00646
