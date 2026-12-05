module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, "On the shape of correlation
   matrices for unitaries", arXiv:2308.03345, https://arxiv.org/abs/2308.03345, DOI:
   https://doi.org/10.7146/math.scand.a-142800. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.FinitaryPerm
public import Papers.arxiv_2308_03345.Defs

import PaperLib.Analysis.VonNeumannAlgebra.SymmetryProduct
import PaperLib.Analysis.VonNeumannAlgebra.TracialApprox
import PaperLib.Analysis.VonNeumannAlgebra.TypeII1
import Mathlib.NumberTheory.Real.Irrational

/-!
# Non-Closure of Unitary Correlation Matrices for $n \ge 8$

This module formalizes all results of Section 2 of Michiya Mori, *"On the shape of correlation
matrices for unitaries"* (`arXiv:2308.03345`), strictly under standard Lean axioms:
1. **`Papers.arxiv_2308_03345.unitary_isSelfAdjoint_tfae`**: three-way characterization of
   self-adjoint unitaries in a concrete von Neumann algebra with faithful tracial state $\tau$:
   $U = U^* \iff (U + i I)/\sqrt{2} \in \mathcal{U}(M) \iff
   \exists V \in \mathcal{U}(M),\; \sqrt{2}\,\mathrm{Re}\,\tau(U^* V) -
   \mathrm{Im}\,\tau(U - \sqrt{2} V) = 2$.
2. **`Papers.arxiv_2308_03345.unitaryCorrelationMatrix_finitaryPermTrace_mem_closure`**: because
   $L(S_\infty)$ is approximately finite-dimensional (`isAFD_finitaryPermVNA`), every unitary
   correlation matrix from $L(S_\infty)$ belongs to $\overline{\mathcal{F}_{\mathrm{fin}}(n)}$.
3. **`Papers.arxiv_2308_03345.not_isClosed_unitaryCorrelationMatricesFin`** and
   **`Papers.arxiv_2308_03345.not_isCompact_unitaryCorrelationMatricesFin`**: for every $n \ge 8$,
   the set $\mathcal{F}_{\mathrm{fin}}(n)$ is neither closed nor compact (giving $n_3 \le 8$),
   witnessed by an $n$-tuple built from a four-symmetry factorization of $e^{2\pi i \sqrt{2}} I$ in
   $L(S_\infty)$.
4. **Separation and small-$n$ boundary**: $\mathcal{F}_{\mathrm{fin}}(n) \subsetneq
   \mathcal{G}(n)$ for $n \ge 8$, while $\mathcal{F}_{\mathrm{fin}}(0)$ is closed.

## Main declarations

* `Papers.arxiv_2308_03345.unitary_isSelfAdjoint_tfae`: three-way characterization of symmetries
  via unitarity of $(U + i I)/\sqrt{2}$ and tracial correlation alignment.
* `Papers.arxiv_2308_03345.unitaryCorrelationMatrix_finitaryPermTrace_mem_closure`: closure
  approximation of unitary correlation matrices from $L(S_\infty)$ by
  $\mathcal{F}_{\mathrm{fin}}(n)$.
* `Papers.arxiv_2308_03345.not_isClosed_unitaryCorrelationMatricesFin`: main theorem that
  $\mathcal{F}_{\mathrm{fin}}(n)$ is not closed for $n \ge 8$.
* `Papers.arxiv_2308_03345.not_isCompact_unitaryCorrelationMatricesFin`,
  `Papers.arxiv_2308_03345.minNonCompactUnitaryDim_le_eight`,
  `Papers.arxiv_2308_03345.two_le_minNonCompactUnitaryDim`: non-compactness for $n \ge 8$ and the
  Problem 1.3 threshold bounds $2 \le n_3 \le 8$.
* `Papers.arxiv_2308_03345.exists_mem_unitaryCorrelationMatrices_not_mem_fin`: strict separation
  $\mathcal{F}_{\mathrm{fin}}(n) \subsetneq \mathcal{G}(n)$ for $n \ge 8$.
* `Papers.arxiv_2308_03345.isClosed_unitaryCorrelationMatricesFin_zero`,
  `Papers.arxiv_2308_03345.isCompact_unitaryCorrelationMatricesFin_one`: small-$n$ closure and
  compactness at $n = 0, 1$.

## Source correspondence

* `main.tex`:
  * Section 2, `\label{sach}`: `unitary_isSelfAdjoint_tfae`.
  * Section 2, second Lemma (Bhat–Nayak–Shankar Proposition 3.12):
    `VonNeumannAlgebra.exists_four_symmetries_prod_eq_exp_of_isTypeII1`.
  * Section 2, determinant remark in $M_n(\mathbb{C})$ and finite-dimensional von Neumann algebras:
    `Matrix.det_prod_selfAdjoint_unitary_eq_one_or_neg_one`,
    `VonNeumannAlgebra.not_prod_selfAdjoint_unitaries_eq_exp_of_finiteDimensional`.
  * Section 2, `\label{main}` and Section 1 (`n_3 ≤ 8` for Problem 1.3):
    `not_isClosed_unitaryCorrelationMatricesFin`, `not_isCompact_unitaryCorrelationMatricesFin`,
    `minNonCompactUnitaryDim_le_eight`, `two_le_minNonCompactUnitaryDim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_03345

open scoped ComplexOrder InnerProductSpace Matrix Topology
open Filter VonNeumannAlgebra

section SymmetryCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma positiveLinearMap_im_of_isSelfAdjoint {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    {a : M} (ha : IsSelfAdjoint a) : (τ a).im = 0 := by
  have him0 : ∀ y : M, (τ (star y * y)).im = 0 := fun y ↦
    (Complex.nonneg_iff.mp (map_nonneg τ (star_mul_self_nonneg y))).2.symm
  have h2a : (2 : ℂ) • a = star (a + 1) * (a + 1) - star a * a - star (1 : M) * 1 := by
    rw [star_add, star_one, ha.star_eq, add_mul, mul_add, mul_add, one_mul, mul_one]
    have hsum : a + a = (2 : ℂ) • a := by rw [← one_add_one_eq_two, add_smul, one_smul]
    calc (2 : ℂ) • a = a + a := hsum.symm
      _ = (a * a + a + (a + 1)) - a * a - 1 * 1 := by rw [one_mul]; abel
  have him2 := congrArg (fun z : ℂ ↦ z.im) (congrArg τ h2a)
  rw [map_smul, smul_eq_mul, Complex.mul_im, map_sub, map_sub, Complex.sub_im, Complex.sub_im,
    him0 (a + 1), him0 a, him0 1] at him2
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, sub_zero] at him2
  linarith

private lemma positiveLinearMap_map_star {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (x : M) :
    τ (star x) = star (τ x) := by
  let a : M := (2⁻¹ : ℂ) • (x + star x)
  let b : M := (-(2⁻¹ : ℂ) * Complex.I) • (x - star x)
  have ha : IsSelfAdjoint a := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    simp [a]
  have hb : IsSelfAdjoint b := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star,
      show star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I by simp,
      ← neg_sub x (star x), smul_neg, ← neg_smul]
    congr 1; ring
  have hxa : x = a + Complex.I • b := by
    simp only [a, b, smul_smul, smul_add, smul_sub]
    have hci : Complex.I * (-2⁻¹ * Complex.I) = 2⁻¹ := by
      calc Complex.I * (-2⁻¹ * Complex.I) = -2⁻¹ * (Complex.I * Complex.I) := by ring
        _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring
    have hhalf : (2⁻¹ : ℂ) • x + (2⁻¹ : ℂ) • x = x := by rw [← add_smul]; norm_num
    rw [hci]
    calc x = ((2⁻¹ : ℂ) • x + (2⁻¹ : ℂ) • x) + ((2⁻¹ : ℂ) • star x - (2⁻¹ : ℂ) • star x) := by
          rw [hhalf, sub_self, add_zero]
      _ = _ := by abel
  have hstar_x : star x = a - Complex.I • b := by
    calc star x = star (a + Complex.I • b) := congrArg star hxa
      _ = star a + star (Complex.I • b) := star_add _ _
      _ = a - Complex.I • b := by
          rw [ha.star_eq, star_smul, hb.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
            sub_eq_add_neg]
  obtain ⟨a₀, b₀, ha₀, hb₀, hx₀, hsx₀⟩ :
      ∃ a₀ b₀ : M, IsSelfAdjoint a₀ ∧ IsSelfAdjoint b₀ ∧
        x = a₀ + Complex.I • b₀ ∧ star x = a₀ - Complex.I • b₀ :=
    ⟨a, b, ha, hb, hxa, hstar_x⟩
  have ha_im := positiveLinearMap_im_of_isSelfAdjoint τ ha₀
  have hb_im := positiveLinearMap_im_of_isSelfAdjoint τ hb₀
  rw [hsx₀, hx₀, map_sub, map_add, map_smul, smul_eq_mul]
  apply Complex.ext
  · simp [hb_im]
  · simp [ha_im, hb_im]

private lemma isSelfAdjoint_iff_unitary_mul_inv_sqrt_two {M : VonNeumannAlgebra H} (U : unitary M) :
    IsSelfAdjoint (U : M) ↔
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((U : M) + Complex.I • (1 : M))) ∈ unitary M := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hr2 : r * r = 2 := by
    dsimp only [r]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hrinv2 : r⁻¹ * r⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, hr2]
  have hr_star : star r⁻¹ = r⁻¹ := by
    dsimp only [r]
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  let W : M := r⁻¹ • ((U : M) + Complex.I • (1 : M))
  have huL : star (U : M) * (U : M) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem U)).1
  have huR : (U : M) * star (U : M) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem U)).2
  have hstar_add : star ((U : M) + Complex.I • (1 : M)) = star (U : M) - Complex.I • (1 : M) := by
    rw [star_add, star_smul, star_one, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hprod_L : star W * W =
      (2 : ℂ)⁻¹ • ((2 : ℂ) • (1 : M) + Complex.I • (star (U : M) - (U : M))) := by
    dsimp only [W]
    rw [star_smul, hr_star, smul_mul_assoc, mul_smul_comm, smul_smul, hrinv2, hstar_add]
    congr 1
    rw [sub_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_one, one_mul, one_mul, smul_smul, Complex.I_mul_I, huL, neg_one_smul, smul_sub,
      ← one_add_one_eq_two, add_smul, one_smul]
    abel
  have hprod_R : W * star W =
      (2 : ℂ)⁻¹ • ((2 : ℂ) • (1 : M) + Complex.I • (star (U : M) - (U : M))) := by
    dsimp only [W]
    rw [star_smul, hr_star, smul_mul_assoc, mul_smul_comm, smul_smul, hrinv2, hstar_add]
    congr 1
    rw [add_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_one, one_mul, one_mul, smul_smul, Complex.I_mul_I, huR, neg_one_smul, smul_sub,
      ← one_add_one_eq_two, add_smul, one_smul]
    abel
  constructor
  · intro hsa
    have hL : star W * W = 1 := by
      rw [hprod_L, hsa.star_eq, sub_self, smul_zero, add_zero, smul_smul]
      norm_num
    have hR : W * star W = 1 := by
      rw [hprod_R, hsa.star_eq, sub_self, smul_zero, add_zero, smul_smul]
      norm_num
    exact Unitary.mem_iff.mpr ⟨hL, hR⟩
  · intro hW
    have hL : star W * W = 1 := (Unitary.mem_iff.mp hW).1
    have hexp : star W * W = 1 + (2 : ℂ)⁻¹ • (Complex.I • (star (U : M) - (U : M))) := by
      rw [hprod_L, smul_add, smul_smul]
      norm_num
    rw [hexp] at hL
    have h0 : (2 : ℂ)⁻¹ • (Complex.I • (star (U : M) - (U : M))) = 0 := by
      calc (2 : ℂ)⁻¹ • (Complex.I • (star (U : M) - (U : M)))
          = (1 + (2 : ℂ)⁻¹ • (Complex.I • (star (U : M) - (U : M)))) - 1 := by abel
        _ = 1 - 1 := by rw [hL]
        _ = 0 := sub_self 1
    have h1 : Complex.I • (star (U : M) - (U : M)) = 0 :=
      smul_right_injective M (by norm_num : (2 : ℂ)⁻¹ ≠ 0) (h0.trans (smul_zero _).symm)
    have h2 : star (U : M) - (U : M) = 0 :=
      smul_right_injective M Complex.I_ne_zero (h1.trans (smul_zero _).symm)
    exact sub_eq_zero.mp h2

private lemma sach_trace_identity {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ1 : τ 1 = 1) (U V : unitary M) :
    let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let Z : M := (U : M) + Complex.I • (1 : M) - r • (V : M)
    τ (star Z * Z) = ((2 * (2 - (Real.sqrt 2 * (τ (star (U : M) * (V : M))).re -
      (τ ((U : M) - r • (V : M))).im)) : ℝ) : ℂ) := by
  intro r Z
  have hr2 : r * r = 2 := by
    dsimp only [r]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hr_star : star r = r := by
    dsimp only [r]
    rw [Complex.star_def, Complex.conj_ofReal]
  have huL : star (U : M) * (U : M) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem U)).1
  have hvL : star (V : M) * (V : M) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem V)).1
  have hZ : star Z * Z =
      (4 : ℂ) • (1 : M) + ((-Complex.I) • (U : M) + Complex.I • star (U : M)) +
        ((r * Complex.I) • (V : M) + (-(r * Complex.I)) • star (V : M)) -
        r • (star (U : M) * (V : M) + star (V : M) * (U : M)) := by
    have hstarZ : star Z = star (U : M) - Complex.I • (1 : M) - r • star (V : M) := by
      dsimp only [Z]
      rw [star_sub, star_add, star_smul, star_smul, star_one, Complex.star_def, Complex.conj_I,
        RCLike.star_def.symm, hr_star, neg_smul, ← sub_eq_add_neg]
    have hmul : (star (U : M) - Complex.I • (1 : M) - r • star (V : M)) *
        ((U : M) + Complex.I • (1 : M) - r • (V : M)) =
        (star (U : M) * (U : M) + Complex.I • star (U : M) - r • (star (U : M) * (V : M))) -
          (Complex.I • (U : M) + (Complex.I * Complex.I) • (1 : M) - (r * Complex.I) • (V : M)) -
          (r • (star (V : M) * (U : M)) + (r * Complex.I) • star (V : M) -
            (r * r) • (star (V : M) * (V : M))) := by
      simp only [sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub,
        one_mul, mul_one, smul_smul, mul_comm Complex.I r]
      abel
    rw [hstarZ, hmul, huL, hvL, hr2, Complex.I_mul_I, smul_add]
    simp only [neg_smul, one_smul]
    have h2_1 : (2 : ℂ) • (1 : M) = (1 : M) + 1 := by
      rw [← one_add_one_eq_two, add_smul, one_smul]
    have h4_1 : (4 : ℂ) • (1 : M) = (1 : M) + 1 + (1 + 1) := by
      have hc : (4 : ℂ) = 2 + 2 := by norm_num
      rw [hc, add_smul, h2_1]
    rw [h2_1, h4_1]
    abel
  have hUV_star : τ (star (V : M) * (U : M)) = star (τ (star (U : M) * (V : M))) := by
    rw [← positiveLinearMap_map_star τ (star (U : M) * (V : M)), star_mul, star_star]
  have hlhs : τ (star Z * Z) =
      (4 : ℂ) • (1 : ℂ) + ((-Complex.I) • τ (U : M) + Complex.I • star (τ (U : M))) +
        ((r * Complex.I) • τ (V : M) + (-(r * Complex.I)) • star (τ (V : M))) -
        r • (τ (star (U : M) * (V : M)) + star (τ (star (U : M) * (V : M)))) := by
    simp only [hZ, map_sub, map_add, map_smul, hτ1, positiveLinearMap_map_star τ (U : M),
      positiveLinearMap_map_star τ (V : M), hUV_star]
  rw [hlhs, map_sub, map_smul]
  generalize τ (U : M) = zU
  generalize τ (V : M) = zV
  generalize τ (star (U : M) * (V : M)) = zUV
  simp only [smul_eq_mul, r]
  apply Complex.ext
  · simp; ring
  · simp

/-- **Mori Lemma:** in a concrete von Neumann algebra `M` with faithful tracial
state `τ`, a unitary `U ∈ unitary M` is self-adjoint if and only if `(U + i • 1) / √2` is unitary,
if and only if `∃ V ∈ unitary M, √2 Re τ(U* V) - Im τ(U - √2 V) = 2`. -/
theorem unitary_isSelfAdjoint_tfae {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) (U : unitary M) :
    List.TFAE [
      IsSelfAdjoint (U : M),
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((U : M) + Complex.I • (1 : M))) ∈ unitary M,
      ∃ V : unitary M,
        Real.sqrt 2 * (τ (star (U : M) * (V : M))).re -
          (τ ((U : M) - ((Real.sqrt 2 : ℝ) : ℂ) • (V : M))).im = 2
    ] := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  tfae_have 1 ↔ 2 := isSelfAdjoint_iff_unitary_mul_inv_sqrt_two U
  tfae_have 2 → 3 := fun hW ↦ by
    let V : unitary M := ⟨r⁻¹ • ((U : M) + Complex.I • (1 : M)), hW⟩
    refine ⟨V, ?_⟩
    have hZ0 : (U : M) + Complex.I • (1 : M) - r • (V : M) = 0 := by
      change (U : M) + Complex.I • (1 : M) - r • (r⁻¹ • ((U : M) + Complex.I • (1 : M))) = 0
      rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul, sub_self]
    have hid := sach_trace_identity hτ.map_one U V
    change τ (star ((U : M) + Complex.I • (1 : M) - r • (V : M)) *
        ((U : M) + Complex.I • (1 : M) - r • (V : M))) = _ at hid
    rw [hZ0, mul_zero, map_zero] at hid
    have hre := congrArg Complex.re hid.symm
    rw [Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  tfae_have 3 → 2 := fun ⟨V, hV⟩ ↦ by
    have hid := sach_trace_identity hτ.map_one U V
    have hsub : Real.sqrt 2 * (τ (star (U : M) * (V : M))).re -
        (τ ((U : M) - r • (V : M))).im = 2 := hV
    have hid' : τ (star ((U : M) + Complex.I • (1 : M) - r • (V : M)) *
        ((U : M) + Complex.I • (1 : M) - r • (V : M))) =
        ((2 * (2 - (Real.sqrt 2 * (τ (star (U : M) * (V : M))).re -
          (τ ((U : M) - r • (V : M))).im)) : ℝ) : ℂ) := hid
    rw [hsub, sub_self, mul_zero, Complex.ofReal_zero] at hid'
    have hZ0 := hfaith _ hid'
    have hV_eq : (V : M) = r⁻¹ • ((U : M) + Complex.I • (1 : M)) := by
      have h1 : r • (V : M) = (U : M) + Complex.I • (1 : M) := (sub_eq_zero.mp hZ0).symm
      calc (V : M) = r⁻¹ • (r • (V : M)) := by rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
        _ = r⁻¹ • ((U : M) + Complex.I • (1 : M)) := by rw [h1]
    rw [← hV_eq]
    exact V.2
  tfae_finish

end SymmetryCharacterization

section MainTheorem

/-- Every unitary correlation matrix coming from `finitaryPermVNA` ($L(S_\infty)$) with trace
`finitaryPermTrace` lies in the closure of $\mathcal{F}_{\mathrm{fin}}(n)$. -/
theorem unitaryCorrelationMatrix_finitaryPermTrace_mem_closure (n : ℕ)
    (U : Fin n → unitary finitaryPermVNA) :
    unitaryCorrelationMatrix finitaryPermTrace U ∈ closure (unitaryCorrelationMatricesFin n) := by
  classical
  let ξ₀ : lp (fun _ : Equiv.Perm.FinitaryPerm ↦ ℂ) 2 := groupDelta (1 : Equiv.Perm.FinitaryPerm)
  have hξ₀ : ‖ξ₀‖ = 1 := by
    have hsq : ‖ξ₀‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have h1 : ⟪ξ₀, ξ₀⟫_ℂ = 1 := by
        change ⟪groupDelta (1 : Equiv.Perm.FinitaryPerm),
          groupDelta (1 : Equiv.Perm.FinitaryPerm)⟫_ℂ = 1
        rw [groupDelta_eq_single, lp.inner_single_left, lp.single_apply_self]
        simp
      rw [h1, RCLike.one_re]
    nlinarith [norm_nonneg ξ₀]
  have hex : ∀ m : ℕ, ∃ (M : VonNeumannAlgebra (lp (fun _ : Equiv.Perm.FinitaryPerm ↦ ℂ) 2))
      (_ : FiniteDimensional ℂ M) (τM : M →ₚ[ℂ] ℂ) (V : Fin n → unitary M),
      τM.IsTracialState ∧
      ∀ i j : Fin n,
        ‖τM (star (V j : M) * (V i : M)) -
          finitaryPermTrace (star (U j : finitaryPermVNA) * (U i : finitaryPermVNA))‖ <
            ((m + 1 : ℝ))⁻¹ := fun m ↦
    exists_finiteDimensional_unitaries_approx_of_isAFD isAFD_finitaryPermVNA
      isTracialState_finitaryPermTrace ξ₀ hξ₀ (fun _ ↦ rfl) n U
      (by positivity : 0 < ((m + 1 : ℝ))⁻¹)
  choose M hMfin τM V hτM happrox using hex
  let seq : ℕ → Matrix (Fin n) (Fin n) ℂ := fun m ↦ unitaryCorrelationMatrix (τM m) (V m)
  refine mem_closure_of_tendsto (f := seq) (b := atTop) ?_ ?_
  · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖seq m i j - unitaryCorrelationMatrix finitaryPermTrace U i j‖
        < ((m + 1 : ℝ))⁻¹ := happrox m i j
      _ ≤ ((N + 1 : ℝ))⁻¹ := by gcongr
      _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
      _ < ε := hN
  · exact Filter.Eventually.of_forall fun m ↦
      ⟨lp (fun _ : Equiv.Perm.FinitaryPerm ↦ ℂ) 2, inferInstance, inferInstance, inferInstance,
        M m, hMfin m, τM m, V m, hτM m, rfl⟩

private lemma unitary_mul_inv_sqrt_two_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (S : unitary M) (hS : IsSelfAdjoint (S : M)) :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((S : M) + Complex.I • (1 : M))) ∈ unitary M :=
  (isSelfAdjoint_iff_unitary_mul_inv_sqrt_two S).mp hS

private noncomputable def moriUnitaryTuple {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    (S₁ S₂ S₃ S₄ : unitary R)
    (hS₁ : IsSelfAdjoint (S₁ : R))
    (hS₂ : IsSelfAdjoint (S₂ : R))
    (hS₃ : IsSelfAdjoint (S₃ : R))
    (hS₄ : IsSelfAdjoint (S₄ : R)) (n : ℕ) :
    Fin n → unitary R := fun i ↦
  let W₁ : unitary R := ⟨_, unitary_mul_inv_sqrt_two_mem S₁ hS₁⟩
  let W₂ : unitary R := ⟨_, unitary_mul_inv_sqrt_two_mem S₂ hS₂⟩
  let W₃ : unitary R := ⟨_, unitary_mul_inv_sqrt_two_mem S₃ hS₃⟩
  let W₄ : unitary R := ⟨_, unitary_mul_inv_sqrt_two_mem S₄ hS₄⟩
  match i.val with
  | 0 => 1
  | 1 => S₁
  | 2 => S₁ * S₂
  | 3 => S₁ * S₂ * S₃
  | 4 => W₁
  | 5 => S₁ * W₂
  | 6 => (S₁ * S₂) * W₃
  | 7 => W₄
  | _ => 1

private lemma sach_eval_selfAdjoint_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (S : unitary M) (hS : IsSelfAdjoint (S : M)) :
    let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let W : M := r⁻¹ • ((S : M) + Complex.I • (1 : M))
    Real.sqrt 2 * (τ (star (S : M) * W)).re - (τ ((S : M) - r • W)).im = 2 := by
  intro r W
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hSS : star (S : M) * (S : M) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem S)).1
  have hSW : star (S : M) * W = r⁻¹ • ((1 : M) + Complex.I • (S : M)) := by
    dsimp only [W]
    rw [mul_smul_comm, mul_add, hSS, mul_smul_comm, mul_one, hS.star_eq]
  have hdiff : (S : M) - r • W = (-Complex.I) • (1 : M) := by
    dsimp only [W]
    rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul, neg_smul, sub_add_eq_sub_sub, sub_self,
      zero_sub]
  rw [hSW, hdiff, map_smul, map_add, map_smul, hτ.map_one, map_smul, hτ.map_one]
  have hSim : (τ (S : M)).im = 0 := positiveLinearMap_im_of_isSelfAdjoint τ hS
  have hT1 : Real.sqrt 2 * (r⁻¹ • ((1 : ℂ) + Complex.I • τ (S : M))).re = 1 := by
    have hmul : (r * (r⁻¹ * ((1 : ℂ) + Complex.I * τ (S : M)))).re =
        Real.sqrt 2 * (r⁻¹ • ((1 : ℂ) + Complex.I • τ (S : M))).re := by
      dsimp only [r, smul_eq_mul]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← hmul, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
    simp [hSim]
  have hT2 : ((-Complex.I) • (1 : ℂ)).im = -1 := by simp
  rw [hT1, hT2]
  norm_num

private lemma sach_eval_of_corr_eq {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τR : R →ₚ[ℂ] ℂ} (hτR_tr : τR.IsTracialState)
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {M' : VonNeumannAlgebra H'}
    {τ' : M' →ₚ[ℂ] ℂ} (hτ'_tr : τ'.IsTracialState) (hτ'_faith : τ'.IsFaithful)
    (a b c : unitary M') (S : unitary R) (hS : IsSelfAdjoint (S : R))
    (hab : τ' (star (a : M') * (b : M')) = τR (S : R))
    (hac : τ' (star (a : M') * (c : M')) =
      τR (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((S : R) + Complex.I • 1)))
    (hbc : τ' (star (b : M') * (c : M')) =
      τR (star (S : R) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((S : R) + Complex.I • 1)))) :
    IsSelfAdjoint (star (a : M') * (b : M')) := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let X : unitary M' := a⁻¹ * b
  let Y : unitary M' := a⁻¹ * c
  have hX_coe : (X : M') = star (a : M') * (b : M') := rfl
  have hY_coe : (Y : M') = star (a : M') * (c : M') := rfl
  have hXY : star (X : M') * (Y : M') = star (b : M') * (c : M') := by
    rw [hX_coe, hY_coe, star_mul, star_star, mul_assoc, ← mul_assoc (a : M'),
      (Unitary.mem_iff.mp (SetLike.coe_mem a)).2, one_mul]
  have h1 : τ' (star (X : M') * (Y : M')) =
      τR (star (S : R) * (r⁻¹ • ((S : R) + Complex.I • 1))) := by
    rw [hXY, hbc]
  have h2 : τ' ((X : M') - r • (Y : M')) =
      τR ((S : R) - r • (r⁻¹ • ((S : R) + Complex.I • 1))) := by
    rw [map_sub, map_smul, hX_coe, hY_coe, hab, hac, ← map_smul, ← map_sub]
  have heq2 : Real.sqrt 2 * (τ' (star (X : M') * (Y : M'))).re -
      (τ' ((X : M') - r • (Y : M'))).im = 2 := by
    rw [h1, h2]
    exact sach_eval_selfAdjoint_witness hτR_tr S hS
  have htfae : IsSelfAdjoint (X : M') ↔
      ∃ V : unitary M', Real.sqrt 2 * (τ' (star (X : M') * (V : M'))).re -
        (τ' ((X : M') - r • (V : M'))).im = 2 :=
    (unitary_isSelfAdjoint_tfae hτ'_tr hτ'_faith X).out 1 3
  exact htfae.mpr ⟨Y, heq2⟩

private lemma sach_eval_of_corr_eq_phase {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τR : R →ₚ[ℂ] ℂ} (hτR_tr : τR.IsTracialState)
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {M' : VonNeumannAlgebra H'}
    {τ' : M' →ₚ[ℂ] ℂ} (hτ'_tr : τ'.IsTracialState) (hτ'_faith : τ'.IsFaithful)
    (a b c : unitary M') (ζ : ℂ) (hζ_norm : star ζ * ζ = 1) (hζ_norm' : ζ * star ζ = 1)
    (S : unitary R) (hS : IsSelfAdjoint (S : R))
    (hab : τ' (star (a : M') * (b : M')) = τR (ζ • (S : R)))
    (hac : τ' (star (a : M') * (c : M')) =
      τR (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((S : R) + Complex.I • 1)))
    (hbc : τ' (star (b : M') * (c : M')) =
      τR (star (ζ • (S : R)) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((S : R) + Complex.I • 1)))) :
    IsSelfAdjoint (star ζ • (star (a : M') * (b : M'))) := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let X4_val : M' := star ζ • (star (a : M') * (b : M'))
  have hX4_mem : X4_val ∈ unitary M' := by
    rw [Unitary.mem_iff]
    have hunit : (star (a : M') * (b : M')) ∈ unitary M' := (a⁻¹ * b).2
    constructor
    · change star (star ζ • (star (a : M') * (b : M'))) *
          (star ζ • (star (a : M') * (b : M'))) = 1
      rw [star_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul, hζ_norm',
        (Unitary.mem_iff.mp hunit).1, one_smul]
    · change (star ζ • (star (a : M') * (b : M'))) *
          star (star ζ • (star (a : M') * (b : M'))) = 1
      rw [star_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul, hζ_norm,
        (Unitary.mem_iff.mp hunit).2, one_smul]
  let X4 : unitary M' := ⟨X4_val, hX4_mem⟩
  let Y : unitary M' := a⁻¹ * c
  have hX4_coe : (X4 : M') = star ζ • (star (a : M') * (b : M')) := rfl
  have hY_coe : (Y : M') = star (a : M') * (c : M') := rfl
  have hXY : star (X4 : M') * (Y : M') = ζ • (star (b : M') * (c : M')) := by
    change star (star ζ • (star (a : M') * (b : M'))) * (star (a : M') * (c : M')) = _
    rw [star_smul, star_star, star_mul, star_star, smul_mul_assoc, mul_assoc,
      ← mul_assoc (a : M'), (Unitary.mem_iff.mp (SetLike.coe_mem a)).2, one_mul]
  have h1 : τ' (star (X4 : M') * (Y : M')) =
      τR (star (S : R) * (r⁻¹ • ((S : R) + Complex.I • 1))) := by
    rw [hXY, map_smul, hbc, star_smul, smul_mul_assoc, map_smul, smul_smul, hζ_norm', one_smul]
  have h2 : τ' ((X4 : M') - r • (Y : M')) =
      τR ((S : R) - r • (r⁻¹ • ((S : R) + Complex.I • 1))) := by
    rw [hX4_coe, map_sub, map_smul, map_smul, hY_coe, hab, hac, map_smul, smul_smul, hζ_norm,
      one_smul, ← map_smul, ← map_sub]
  have heq2 : Real.sqrt 2 * (τ' (star (X4 : M') * (Y : M'))).re -
      (τ' ((X4 : M') - r • (Y : M'))).im = 2 := by
    rw [h1, h2]
    exact sach_eval_selfAdjoint_witness hτR_tr S hS
  have htfae : IsSelfAdjoint (X4 : M') ↔
      ∃ V : unitary M', Real.sqrt 2 * (τ' (star (X4 : M') * (V : M'))).re -
        (τ' ((X4 : M') - r • (V : M'))).im = 2 :=
    (unitary_isSelfAdjoint_tfae hτ'_tr hτ'_faith X4).out 1 3
  exact htfae.mpr ⟨Y, heq2⟩

private lemma mori_tuple_not_mem_fin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : VonNeumannAlgebra H}
    {τR : R →ₚ[ℂ] ℂ} (hτR_tr : τR.IsTracialState) {n : ℕ} (hn : 8 ≤ n)
    (S₁ S₂ S₃ S₄ : unitary R)
    (hS₁ : IsSelfAdjoint (S₁ : R))
    (hS₂ : IsSelfAdjoint (S₂ : R))
    (hS₃ : IsSelfAdjoint (S₃ : R))
    (hS₄ : IsSelfAdjoint (S₄ : R))
    (hprod : (S₁ : R) * S₂ * S₃ * S₄ =
      Complex.exp (2 * Real.pi * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) • (1 : R)) :
    unitaryCorrelationMatrix τR
      (moriUnitaryTuple S₁ S₂ S₃ S₄ hS₁ hS₂ hS₃ hS₄ n) ∉ unitaryCorrelationMatricesFin n := by
  intro hmem
  rw [mem_unitaryCorrelationMatricesFin_iff_faithful] at hmem
  obtain ⟨H', _, _, _, M', _, _, τ', V, hτ'_tr, hτ'_faith, hAeq⟩ := hmem
  let U := moriUnitaryTuple S₁ S₂ S₃ S₄ hS₁ hS₂ hS₃ hS₄ n
  have hcorr : ∀ i j : Fin n,
      τ' (star (V j : M') * (V i : M')) = τR (star (U j : R) * (U i : R)) :=
    fun i j ↦ by
      have h := congrArg (fun M ↦ M i j) hAeq
      simpa [unitaryCorrelationMatrix_apply] using h.symm
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let i4 : Fin n := ⟨4, by omega⟩
  let i5 : Fin n := ⟨5, by omega⟩
  let i6 : Fin n := ⟨6, by omega⟩
  let i7 : Fin n := ⟨7, by omega⟩
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))
  have hU0 : (U i0 : R) = 1 := rfl
  have hU1 : (U i1 : R) = S₁ := rfl
  have hU2 : (U i2 : R) = (S₁ : R) * S₂ := rfl
  have hU3 : (U i3 : R) = (S₁ : R) * S₂ * S₃ := rfl
  have hU4 : (U i4 : R) = r⁻¹ • ((S₁ : R) + Complex.I • 1) := rfl
  have hU5 : (U i5 : R) = (S₁ : R) * (r⁻¹ • ((S₂ : R) + Complex.I • 1)) := rfl
  have hU6 : (U i6 : R) = ((S₁ : R) * S₂) * (r⁻¹ • ((S₃ : R) + Complex.I • 1)) := rfl
  have hU7 : (U i7 : R) = r⁻¹ • ((S₄ : R) + Complex.I • 1) := rfl
  have h1sq : star (S₁ : R) * (S₁ : R) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem S₁)).1
  have h2sq : star (S₂ : R) * (S₂ : R) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem S₂)).1
  have h4sq : (S₄ : R) * (S₄ : R) = 1 := by
    calc (S₄ : R) * (S₄ : R)
        = (S₄ : R) * star (S₄ : R) := by rw [hS₄.star_eq]
      _ = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem S₄)).2
  have hU3_eq : (U i3 : R) = ζ • (S₄ : R) := by
    rw [hU3]
    calc (S₁ : R) * S₂ * S₃
        = ((S₁ : R) * S₂ * S₃) * ((S₄ : R) * S₄) := by rw [h4sq, mul_one]
      _ = ((S₁ : R) * S₂ * S₃ * S₄) * S₄ := by simp only [mul_assoc]
      _ = (ζ • (1 : R)) * S₄ := by rw [hprod]
      _ = ζ • (S₄ : R) := by rw [smul_mul_assoc, one_mul]
  have hX1_sa : IsSelfAdjoint (star (V i0 : M') * (V i1 : M')) :=
    sach_eval_of_corr_eq hτR_tr hτ'_tr hτ'_faith (V i0) (V i1) (V i4) S₁ hS₁
      (by rw [hcorr i1 i0]; congr 1; rw [hU0, hU1, star_one, one_mul])
      (by rw [hcorr i4 i0]; congr 1; rw [hU0, hU4, star_one, one_mul])
      (by rw [hcorr i4 i1]; congr 1)
  have hX2_sa : IsSelfAdjoint (star (V i1 : M') * (V i2 : M')) :=
    sach_eval_of_corr_eq hτR_tr hτ'_tr hτ'_faith (V i1) (V i2) (V i5) S₂ hS₂
      (by rw [hcorr i2 i1]; congr 1; rw [hU1, hU2, ← mul_assoc, h1sq, one_mul])
      (by rw [hcorr i5 i1]; congr 1; rw [hU1, hU5, ← mul_assoc, h1sq, one_mul])
      (by rw [hcorr i5 i2]; congr 1
          rw [hU2, hU5, star_mul, mul_assoc, ← mul_assoc (star (S₁ : R)), h1sq, one_mul])
  have hX3_sa : IsSelfAdjoint (star (V i2 : M') * (V i3 : M')) :=
    sach_eval_of_corr_eq hτR_tr hτ'_tr hτ'_faith (V i2) (V i3) (V i6) S₃ hS₃
      (by rw [hcorr i3 i2]; congr 1
          simp only [hU2, hU3, star_mul, mul_assoc]
          rw [← mul_assoc (star (S₁ : R)) (S₁ : R), h1sq, one_mul,
            ← mul_assoc (star (S₂ : R)) (S₂ : R), h2sq, one_mul])
      (by rw [hcorr i6 i2]; congr 1
          simp only [hU2, hU6, star_mul, mul_assoc]
          rw [← mul_assoc (star (S₁ : R)) (S₁ : R), h1sq, one_mul,
            ← mul_assoc (star (S₂ : R)) (S₂ : R), h2sq, one_mul])
      (by rw [hcorr i6 i3]; congr 1
          simp only [hU3, hU6, star_mul, mul_assoc]
          rw [← mul_assoc (star (S₁ : R)) (S₁ : R), h1sq, one_mul,
            ← mul_assoc (star (S₂ : R)) (S₂ : R), h2sq, one_mul])
  have hζ_norm : star ζ * ζ = 1 := by
    dsimp only [ζ]
    rw [RCLike.star_def, Complex.conj_mul', Complex.norm_exp]
    simp
  have hζ_norm' : ζ * star ζ = 1 := by rw [mul_comm, hζ_norm]
  have hX4_sa : IsSelfAdjoint (star ζ • (star (V i0 : M') * (V i3 : M'))) :=
    sach_eval_of_corr_eq_phase hτR_tr hτ'_tr hτ'_faith (V i0) (V i3) (V i7) ζ hζ_norm hζ_norm'
      S₄ hS₄
      (by rw [hcorr i3 i0]; congr 1; rw [hU0, hU3_eq, star_one, one_mul])
      (by rw [hcorr i7 i0]; congr 1; rw [hU0, hU7, star_one, one_mul])
      (by rw [hcorr i7 i3]; congr 1; rw [hU3_eq, hU7])
  let X4_val : M' := star ζ • (star (V i0 : M') * (V i3 : M'))
  have hX4_mem : X4_val ∈ unitary M' := by
    rw [Unitary.mem_iff]
    have hunit : (star (V i0 : M') * (V i3 : M')) ∈ unitary M' := ((V i0)⁻¹ * V i3).2
    constructor
    · change star (star ζ • (star (V i0 : M') * (V i3 : M'))) *
          (star ζ • (star (V i0 : M') * (V i3 : M'))) = 1
      rw [star_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul, hζ_norm',
        (Unitary.mem_iff.mp hunit).1, one_smul]
    · change (star ζ • (star (V i0 : M') * (V i3 : M'))) *
          star (star ζ • (star (V i0 : M') * (V i3 : M'))) = 1
      rw [star_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul, hζ_norm,
        (Unitary.mem_iff.mp hunit).2, one_smul]
  let X4 : unitary M' := ⟨X4_val, hX4_mem⟩
  let Q₁ : unitary M' := (V i0)⁻¹ * V i1
  let Q₂ : unitary M' := (V i1)⁻¹ * V i2
  let Q₃ : unitary M' := (V i2)⁻¹ * V i3
  let Q₄ : unitary M' := star X4
  have hQ₄_sa : IsSelfAdjoint (Q₄ : M') := by
    rw [IsSelfAdjoint]
    change star (star X4_val) = star X4_val
    rw [star_star, hX4_sa.star_eq]
  have hprod_eq : (([Q₁, Q₂, Q₃, Q₄]).map Subtype.val).prod = ζ • (1 : M') := by
    have hV1 : (V i1 : M') * star (V i1 : M') = 1 :=
      (Unitary.mem_iff.mp (SetLike.coe_mem (V i1))).2
    have hV2 : (V i2 : M') * star (V i2 : M') = 1 :=
      (Unitary.mem_iff.mp (SetLike.coe_mem (V i2))).2
    have hV3 : (V i3 : M') * star (V i3 : M') = 1 :=
      (Unitary.mem_iff.mp (SetLike.coe_mem (V i3))).2
    have hV0 : star (V i0 : M') * (V i0 : M') = 1 :=
      (Unitary.mem_iff.mp (SetLike.coe_mem (V i0))).1
    have hQ4_coe : (Q₄ : M') = ζ • (star (V i3 : M') * (V i0 : M')) := by
      change star (star ζ • (star (V i0 : M') * (V i3 : M'))) = _
      rw [star_smul, star_star, star_mul, star_star]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change (star (V i0 : M') * (V i1 : M')) * ((star (V i1 : M') * (V i2 : M')) *
      ((star (V i2 : M') * (V i3 : M')) * (Q₄ : M'))) = ζ • (1 : M')
    rw [hQ4_coe, mul_smul_comm, mul_smul_comm, mul_smul_comm]
    congr 1
    calc (star (V i0 : M') * (V i1 : M')) * ((star (V i1 : M') * (V i2 : M')) *
          ((star (V i2 : M') * (V i3 : M')) * (star (V i3 : M') * (V i0 : M'))))
        = star (V i0 : M') * ((V i1 : M') * star (V i1 : M')) * ((V i2 : M') * star (V i2 : M')) *
            ((V i3 : M') * star (V i3 : M')) * (V i0 : M') := by simp only [mul_assoc]
      _ = 1 := by rw [hV1, mul_one, hV2, mul_one, hV3, mul_one, hV0]
  have hsa_all : ∀ u ∈ ([Q₁, Q₂, Q₃, Q₄] : List (unitary M')), IsSelfAdjoint (u : M') := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hX1_sa
    · exact hX2_sa
    · exact hX3_sa
    · exact hQ₄_sa
  exact not_prod_selfAdjoint_unitaries_eq_exp_of_finiteDimensional (one_ne_zero (α := M'))
    irrational_sqrt_two [Q₁, Q₂, Q₃, Q₄] hsa_all hprod_eq

/-- **Mori's Main Theorem:** for every $n \ge 8$, the set
$\mathcal{F}_{\mathrm{fin}}(n)$ is not closed in $M_n(\mathbb{C})$. -/
theorem not_isClosed_unitaryCorrelationMatricesFin {n : ℕ} (hn : 8 ≤ n) :
    ¬ IsClosed (unitaryCorrelationMatricesFin n) := by
  intro hclosed
  have hR : finitaryPermVNA.IsTypeII1 :=
    isTypeII1_of_isTypeII1Factor isTypeII1Factor_finitaryPermVNA
  obtain ⟨S₁, S₂, S₃, S₄, hS₁, hS₂, hS₃, hS₄, hprod⟩ :=
    exists_four_symmetries_prod_eq_exp_of_isTypeII1 hR (Real.sqrt 2)
  let A := unitaryCorrelationMatrix finitaryPermTrace
    (moriUnitaryTuple S₁ S₂ S₃ S₄ hS₁ hS₂ hS₃ hS₄ n)
  have hA_cl : A ∈ closure (unitaryCorrelationMatricesFin n) :=
    unitaryCorrelationMatrix_finitaryPermTrace_mem_closure n _
  have hA_mem : A ∈ unitaryCorrelationMatricesFin n := hclosed.closure_eq ▸ hA_cl
  exact mori_tuple_not_mem_fin isTracialState_finitaryPermTrace hn S₁ S₂ S₃ S₄ hS₁ hS₂ hS₃ hS₄
    hprod hA_mem

/-- Corollary ($n_3 \le 8$ for Problem 1.3): for every $n \ge 8$, the set
$\mathcal{F}_{\mathrm{fin}}(n)$ is not compact in $M_n(\mathbb{C})$. -/
theorem not_isCompact_unitaryCorrelationMatricesFin {n : ℕ} (hn : 8 ≤ n) :
    ¬ IsCompact (unitaryCorrelationMatricesFin n) :=
  fun hc ↦ not_isClosed_unitaryCorrelationMatricesFin hn hc.isClosed

/-- Main upper bound for Problem 1.3 ($n_3 \le 8$): the threshold dimension
`minNonCompactUnitaryDim` is at most `8`. -/
theorem minNonCompactUnitaryDim_le_eight :
    minNonCompactUnitaryDim ≤ 8 :=
  TauCeti.leastENatBound_le (n := 8)
    ⟨by omega, not_isCompact_unitaryCorrelationMatricesFin (by omega)⟩

/-- For every $n \ge 8$, the same witness lies in $\mathcal{G}(n) \setminus
\mathcal{F}_{\mathrm{fin}}(n)$, establishing the strict inclusion
$\mathcal{F}_{\mathrm{fin}}(n) \subsetneq \mathcal{G}(n)$. -/
theorem exists_mem_unitaryCorrelationMatrices_not_mem_fin {n : ℕ} (hn : 8 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ,
      A ∈ unitaryCorrelationMatrices n ∧ A ∉ unitaryCorrelationMatricesFin n := by
  have hR : finitaryPermVNA.IsTypeII1 :=
    isTypeII1_of_isTypeII1Factor isTypeII1Factor_finitaryPermVNA
  obtain ⟨S₁, S₂, S₃, S₄, hS₁, hS₂, hS₃, hS₄, hprod⟩ :=
    exists_four_symmetries_prod_eq_exp_of_isTypeII1 hR (Real.sqrt 2)
  let U := moriUnitaryTuple S₁ S₂ S₃ S₄ hS₁ hS₂ hS₃ hS₄ n
  refine ⟨unitaryCorrelationMatrix finitaryPermTrace U, ?_, ?_⟩
  · exact ⟨lp (fun _ : Equiv.Perm.FinitaryPerm ↦ ℂ) 2, inferInstance, inferInstance, inferInstance,
      finitaryPermVNA, finitaryPermTrace, U, hR.isProjectionFinite,
      isTracialState_finitaryPermTrace, rfl⟩
  · exact mori_tuple_not_mem_fin isTracialState_finitaryPermTrace hn S₁ S₂ S₃ S₄ hS₁ hS₂ hS₃ hS₄
      hprod

/-- At the trivial dimension $n = 0$, $\mathcal{F}_{\mathrm{fin}}(0)$ is closed. -/
theorem isClosed_unitaryCorrelationMatricesFin_zero :
    IsClosed (unitaryCorrelationMatricesFin 0) := by
  have huniv : unitaryCorrelationMatricesFin 0 = Set.univ := by
    ext A
    simp only [Set.mem_univ, iff_true]
    have h0 := allOnes_mem_unitaryCorrelationMatricesFin 0
    have heq : A = Matrix.of fun _ _ : Fin 0 ↦ (1 : ℂ) := Matrix.ext fun i _ ↦ Fin.elim0 i
    rwa [heq]
  rw [huniv]
  exact isClosed_univ

/-- At dimension $n = 1$, $\mathcal{F}_{\mathrm{fin}}(1)$ is the singleton `{(1)}` and is
compact. -/
theorem isCompact_unitaryCorrelationMatricesFin_one :
    IsCompact (unitaryCorrelationMatricesFin 1) := by
  have hsing : unitaryCorrelationMatricesFin 1 = {Matrix.of fun _ _ : Fin 1 ↦ (1 : ℂ)} := by
    ext A
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, _, _, _, _, τ, U, hτ, rfl⟩
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact unitaryCorrelationMatrix_diag hτ U 0
    · rintro rfl
      exact allOnes_mem_unitaryCorrelationMatricesFin 1
  rw [hsing]
  exact isCompact_singleton

/-- Non-degeneracy lower bound $2 \le n_3$: $\mathcal{F}_{\mathrm{fin}}(n)$ is compact for
$n = 1$. -/
theorem two_le_minNonCompactUnitaryDim :
    (2 : ℕ∞) ≤ minNonCompactUnitaryDim := by
  rw [minNonCompactUnitaryDim_def, TauCeti.le_leastENatBound_iff]
  rintro n ⟨hn_pos, hnc⟩
  by_cases hn1 : n = 1
  · subst hn1
    exact (hnc isCompact_unitaryCorrelationMatricesFin_one).elim
  · have hn2 : 2 ≤ n := by omega
    exact_mod_cast hn2

end MainTheorem

end Papers.arxiv_2308_03345
