module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Keddi, Aicha Nemsi, Abdelfeteh Fareh,
   "On the stability of a double porous elastic system with visco-porous dampings",
   arXiv:2307.12690, https://arxiv.org/abs/2307.12690. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12690.Operator

/-!
# Lax–Milgram Solvability and Zero Resolvent of the Double-Porous Operator

This module constructs the variational Hilbert space
$\mathcal{W} = H_0^1(0,\pi) \times H_*^1(0,\pi) \times H_*^1(0,\pi)$ (`LaxSpace`), proves
continuity and coercivity of the associated bilinear form, lifts weak solutions to
$D(\mathcal{A})$ via one-dimensional elliptic regularity, and proves
bijectivity of $-\mathcal{A}$ and $0 \in \rho(\mathcal{A})$.

## Main declarations

* `LaxSpace`: variational Hilbert space $\mathcal{W}$.
* `exists_doublePorousOperator_eq`, `exists_neg_doublePorousOperator_eq`: Lax–Milgram and
  elliptic-regularity surjectivity of $\mathcal{A}$ and $-\mathcal{A}$.
* `bijective_neg_doublePorousOperator`, `zero_mem_resolventSet_doublePorousOperator`:
  bijectivity of $-\mathcal{A}$ and $0 \in \rho(\mathcal{A})$.

## Source correspondence

* `main.tex` (`arXiv:2307.12690`):
  - Section 2 (`\label{b}`,
    lines 643–818) — `LaxSpace`, `exists_doublePorousOperator_eq`,
    `zero_mem_resolventSet_doublePorousOperator`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_12690

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Variational Hilbert space `𝒲 = H¹₀(0, π) × H¹_*(0, π) × H¹_*(0, π)` for Lax–Milgram
(`\label{d}`, line 687). -/
@[ext]
structure LaxSpace where
  /-- Elastic displacement component in `H¹₀(0, π)`. -/
  u : H10Pi
  /-- First porous volume-fraction component in `H¹_*(0, π)`. -/
  phi : H1StarPi
  /-- Second porous volume-fraction component in `H¹_*(0, π)`. -/
  psi : H1StarPi

namespace LaxSpace

instance : Zero LaxSpace := ⟨⟨0, 0, 0⟩⟩
instance : Add LaxSpace := ⟨fun V W ↦ ⟨V.u + W.u, V.phi + W.phi, V.psi + W.psi⟩⟩
instance : Neg LaxSpace := ⟨fun V ↦ ⟨-V.u, -V.phi, -V.psi⟩⟩
instance : Sub LaxSpace := ⟨fun V W ↦ ⟨V.u - W.u, V.phi - W.phi, V.psi - W.psi⟩⟩
instance : SMul ℕ LaxSpace := ⟨fun n V ↦ ⟨n • V.u, n • V.phi, n • V.psi⟩⟩
instance : SMul ℤ LaxSpace := ⟨fun n V ↦ ⟨n • V.u, n • V.phi, n • V.psi⟩⟩
instance : SMul ℝ LaxSpace := ⟨fun r V ↦ ⟨r • V.u, r • V.phi, r • V.psi⟩⟩

@[simp] theorem zero_u : (0 : LaxSpace).u = 0 := rfl
@[simp] theorem zero_phi : (0 : LaxSpace).phi = 0 := rfl
@[simp] theorem zero_psi : (0 : LaxSpace).psi = 0 := rfl
@[simp] theorem add_u (V W : LaxSpace) : (V + W).u = V.u + W.u := rfl
@[simp] theorem add_phi (V W : LaxSpace) : (V + W).phi = V.phi + W.phi := rfl
@[simp] theorem add_psi (V W : LaxSpace) : (V + W).psi = V.psi + W.psi := rfl
@[simp] theorem neg_u (V : LaxSpace) : (-V).u = -V.u := rfl
@[simp] theorem neg_phi (V : LaxSpace) : (-V).phi = -V.phi := rfl
@[simp] theorem neg_psi (V : LaxSpace) : (-V).psi = -V.psi := rfl
@[simp] theorem sub_u (V W : LaxSpace) : (V - W).u = V.u - W.u := rfl
@[simp] theorem sub_phi (V W : LaxSpace) : (V - W).phi = V.phi - W.phi := rfl
@[simp] theorem sub_psi (V W : LaxSpace) : (V - W).psi = V.psi - W.psi := rfl
@[simp] theorem smul_u (r : ℝ) (V : LaxSpace) : (r • V).u = r • V.u := rfl
@[simp] theorem smul_phi (r : ℝ) (V : LaxSpace) : (r • V).phi = r • V.phi := rfl
@[simp] theorem smul_psi (r : ℝ) (V : LaxSpace) : (r • V).psi = r • V.psi := rfl

instance : AddCommGroup LaxSpace where
  add_assoc _ _ _ := LaxSpace.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := LaxSpace.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := LaxSpace.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul n V := n • V
  nsmul_zero _ := LaxSpace.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := LaxSpace.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul n V := n • V
  zsmul_zero' _ := LaxSpace.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := LaxSpace.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := LaxSpace.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := LaxSpace.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := LaxSpace.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := LaxSpace.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module ℝ LaxSpace where
  one_smul _ := LaxSpace.ext (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _)
  mul_smul _ _ _ := LaxSpace.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := LaxSpace.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := LaxSpace.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := LaxSpace.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := LaxSpace.ext (zero_smul ℝ _) (zero_smul ℝ _) (zero_smul ℝ _)

instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ LaxSpace where
  inner V W := ⟪V.u, W.u⟫_ℝ + ⟪V.phi, W.phi⟫_ℝ + ⟪V.psi, W.psi⟫_ℝ
  conj_inner_symm V W := by
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm W.u V.u, real_inner_comm W.phi V.phi, real_inner_comm W.psi V.psi]
  re_inner_nonneg V := by
    simp only [RCLike.re_to_real]
    have h1 : 0 ≤ ⟪V.u, V.u⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪V.phi, V.phi⟫_ℝ := real_inner_self_nonneg
    have h3 : 0 ≤ ⟪V.psi, V.psi⟫_ℝ := real_inner_self_nonneg
    linarith only [h1, h2, h3]
  definite V hV := by
    have h1 : 0 ≤ ⟪V.u, V.u⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪V.phi, V.phi⟫_ℝ := real_inner_self_nonneg
    have h3 : 0 ≤ ⟪V.psi, V.psi⟫_ℝ := real_inner_self_nonneg
    have hu : ⟪V.u, V.u⟫_ℝ = 0 := by linarith only [hV, h1, h2, h3]
    have hp : ⟪V.phi, V.phi⟫_ℝ = 0 := by linarith only [hV, h1, h2, h3]
    have hs : ⟪V.psi, V.psi⟫_ℝ = 0 := by linarith only [hV, h1, h2, h3]
    exact LaxSpace.ext (inner_self_eq_zero.mp hu) (inner_self_eq_zero.mp hp)
      (inner_self_eq_zero.mp hs)
  add_left V W Z := by
    simp only [add_u, add_phi, add_psi, inner_add_left]
    ring
  smul_left V W r := by
    simp only [smul_u, smul_phi, smul_psi, inner_smul_left, RCLike.conj_to_real]
    ring

instance instNormedAddCommGroup : NormedAddCommGroup LaxSpace :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance instInnerProductSpace : InnerProductSpace ℝ LaxSpace :=
  InnerProductSpace.ofCore instInnerProductSpaceCore.toCore

@[simp]
theorem norm_sq_eq (V : LaxSpace) :
    ‖V‖ ^ 2 = ‖V.u‖ ^ 2 + ‖V.phi‖ ^ 2 + ‖V.psi‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪V.u, V.u⟫_ℝ + ⟪V.phi, V.phi⟫_ℝ + ⟪V.psi, V.psi⟫_ℝ = _
  simp only [real_inner_self_eq_norm_sq]

theorem norm_u_le (V : LaxSpace) : ‖V.u‖ ≤ ‖V‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg V) ?_
  rw [norm_sq_eq]
  linarith only [sq_nonneg ‖V.phi‖, sq_nonneg ‖V.psi‖]

theorem norm_phi_le (V : LaxSpace) : ‖V.phi‖ ≤ ‖V‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg V) ?_
  rw [norm_sq_eq]
  linarith only [sq_nonneg ‖V.u‖, sq_nonneg ‖V.psi‖]

theorem norm_psi_le (V : LaxSpace) : ‖V.psi‖ ≤ ‖V‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg V) ?_
  rw [norm_sq_eq]
  linarith only [sq_nonneg ‖V.u‖, sq_nonneg ‖V.phi‖]

theorem norm_le_sum (V : LaxSpace) : ‖V‖ ≤ ‖V.u‖ + ‖V.phi‖ + ‖V.psi‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [norm_sq_eq]
  nlinarith only [norm_nonneg V.u, norm_nonneg V.phi, norm_nonneg V.psi]

instance instCompleteSpace : CompleteSpace LaxSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hc_u : CauchySeq (fun n ↦ (s n).u) :=
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 : ‖(s m).u - (s n).u‖ ≤ ‖s m - s n‖ := norm_u_le (s m - s n)
      have h2 : ‖s m - s n‖ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
      simpa only [dist_eq_norm] using h1.trans_lt h2
  have hc_phi : CauchySeq (fun n ↦ (s n).phi) :=
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 : ‖(s m).phi - (s n).phi‖ ≤ ‖s m - s n‖ := norm_phi_le (s m - s n)
      have h2 : ‖s m - s n‖ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
      simpa only [dist_eq_norm] using h1.trans_lt h2
  have hc_psi : CauchySeq (fun n ↦ (s n).psi) :=
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 : ‖(s m).psi - (s n).psi‖ ≤ ‖s m - s n‖ := norm_psi_le (s m - s n)
      have h2 : ‖s m - s n‖ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
      simpa only [dist_eq_norm] using h1.trans_lt h2
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hc_u
  obtain ⟨φ₀, hφ₀⟩ := cauchySeq_tendsto_of_complete hc_phi
  obtain ⟨ψ₀, hψ₀⟩ := cauchySeq_tendsto_of_complete hc_psi
  refine ⟨⟨u₀, φ₀, ψ₀⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hu₀ (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hφ₀ (ε / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hψ₀ (ε / 3) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn₁ : ‖(s n).u - u₀‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN₁ n ((le_max_left _ _).trans hn)
  have hn₂ : ‖(s n).phi - φ₀‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hn₃ : ‖(s n).psi - ψ₀‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hlt := (norm_le_sum (s n - ⟨u₀, φ₀, ψ₀⟩)).trans_lt (by
    change ‖(s n).u - u₀‖ + ‖(s n).phi - φ₀‖ + ‖(s n).psi - ψ₀‖ < ε
    linarith only [hn₁, hn₂, hn₃])
  simpa only [dist_eq_norm] using hlt

end LaxSpace

private def laxBilinFun (p : DoublePorousParams) (V W : LaxSpace) : ℝ :=
  p.mu * ⟪h10DerivL V.u, h10DerivL W.u⟫_ℝ +
    p.b * ⟪h1ValL (V.phi : H1Pi), h10DerivL W.u⟫_ℝ +
    p.d * ⟪h1ValL (V.psi : H1Pi), h10DerivL W.u⟫_ℝ +
    p.alpha * ⟪h1DerivL (V.phi : H1Pi), h1DerivL (W.phi : H1Pi)⟫_ℝ +
    p.beta * ⟪h1DerivL (V.psi : H1Pi), h1DerivL (W.phi : H1Pi)⟫_ℝ +
    p.b * ⟪h10DerivL V.u, h1ValL (W.phi : H1Pi)⟫_ℝ +
    p.alpha1 * ⟪h1ValL (V.phi : H1Pi), h1ValL (W.phi : H1Pi)⟫_ℝ +
    p.alpha3 * ⟪h1ValL (V.psi : H1Pi), h1ValL (W.phi : H1Pi)⟫_ℝ +
    p.beta * ⟪h1DerivL (V.phi : H1Pi), h1DerivL (W.psi : H1Pi)⟫_ℝ +
    p.gamma * ⟪h1DerivL (V.psi : H1Pi), h1DerivL (W.psi : H1Pi)⟫_ℝ +
    p.d * ⟪h10DerivL V.u, h1ValL (W.psi : H1Pi)⟫_ℝ +
    p.alpha3 * ⟪h1ValL (V.phi : H1Pi), h1ValL (W.psi : H1Pi)⟫_ℝ +
    p.alpha2 * ⟪h1ValL (V.psi : H1Pi), h1ValL (W.psi : H1Pi)⟫_ℝ

private def laxEmbed (V : LaxSpace) : EnergyProd :=
  (V.u, 0, V.phi, 0, V.psi, 0)

private lemma laxBilinFun_self_eq_energyInner (p : DoublePorousParams) (V : LaxSpace) :
    laxBilinFun p V V = energyInner p (laxEmbed V) (laxEmbed V) := by
  rw [energyInner_def, kineticInner_def, potentialInner_def]
  dsimp only [laxBilinFun, laxEmbed]
  simp only [EnergyProd.u_def, EnergyProd.v_def, EnergyProd.phi_def, EnergyProd.phiVel_def,
    EnergyProd.psi_def, EnergyProd.psiVel_def, Submodule.coe_zero, inner_zero_left,
    mul_zero, add_zero, zero_add]
  ring

private lemma abs_sum13_le {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : ℝ}
    (h1 : |x1| ≤ b1) (h2 : |x2| ≤ b2) (h3 : |x3| ≤ b3) (h4 : |x4| ≤ b4)
    (h5 : |x5| ≤ b5) (h6 : |x6| ≤ b6) (h7 : |x7| ≤ b7) (h8 : |x8| ≤ b8)
    (h9 : |x9| ≤ b9) (h10 : |x10| ≤ b10) (h11 : |x11| ≤ b11)
    (h12 : |x12| ≤ b12) (h13 : |x13| ≤ b13) :
    |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13| ≤
      b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 := by
  refine (abs_add_le _ x13).trans (add_le_add ?_ h13)
  refine (abs_add_le _ x12).trans (add_le_add ?_ h12)
  refine (abs_add_le _ x11).trans (add_le_add ?_ h11)
  refine (abs_add_le _ x10).trans (add_le_add ?_ h10)
  refine (abs_add_le _ x9).trans (add_le_add ?_ h9)
  refine (abs_add_le _ x8).trans (add_le_add ?_ h8)
  refine (abs_add_le _ x7).trans (add_le_add ?_ h7)
  refine (abs_add_le _ x6).trans (add_le_add ?_ h6)
  refine (abs_add_le _ x5).trans (add_le_add ?_ h5)
  refine (abs_add_le _ x4).trans (add_le_add ?_ h4)
  refine (abs_add_le _ x3).trans (add_le_add ?_ h3)
  exact (abs_add_le x1 x2).trans (add_le_add h1 h2)

private lemma laxBilinFun_add_right (p : DoublePorousParams) (V W₁ W₂ : LaxSpace) :
    laxBilinFun p V (W₁ + W₂) = laxBilinFun p V W₁ + laxBilinFun p V W₂ := by
  dsimp only [laxBilinFun]
  simp only [LaxSpace.add_u, LaxSpace.add_phi, LaxSpace.add_psi, Submodule.coe_add,
    map_add, inner_add_right]
  ring

private lemma laxBilinFun_smul_right (p : DoublePorousParams) (V : LaxSpace) (r : ℝ)
    (W : LaxSpace) :
    laxBilinFun p V (r • W) = r * laxBilinFun p V W := by
  dsimp only [laxBilinFun]
  simp only [LaxSpace.smul_u, LaxSpace.smul_phi, LaxSpace.smul_psi, Submodule.coe_smul,
    map_smul, inner_smul_right]
  ring

private lemma laxBilinFun_add_left (p : DoublePorousParams) (V₁ V₂ W : LaxSpace) :
    laxBilinFun p (V₁ + V₂) W = laxBilinFun p V₁ W + laxBilinFun p V₂ W := by
  dsimp only [laxBilinFun]
  simp only [LaxSpace.add_u, LaxSpace.add_phi, LaxSpace.add_psi, Submodule.coe_add,
    map_add, inner_add_left]
  ring

private lemma laxBilinFun_smul_left (p : DoublePorousParams) (r : ℝ) (V W : LaxSpace) :
    laxBilinFun p (r • V) W = r * laxBilinFun p V W := by
  dsimp only [laxBilinFun]
  simp only [LaxSpace.smul_u, LaxSpace.smul_phi, LaxSpace.smul_psi, Submodule.coe_smul,
    map_smul, inner_smul_left, RCLike.conj_to_real]
  ring

private lemma mul_inner_abs_le (c : ℝ) {f g : L2Pi} {a b : ℝ}
    (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) :
    |c * ⟪f, g⟫_ℝ| ≤ |c| * (a * b) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  exact (abs_real_inner_le_norm f g).trans (mul_le_mul hf hg (norm_nonneg _)
    ((norm_nonneg f).trans hf))

private lemma mul_inner_abs_le_of_nonneg {c : ℝ} (hc : 0 ≤ c) {f g : L2Pi} {a b : ℝ}
    (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) :
    |c * ⟪f, g⟫_ℝ| ≤ c * (a * b) := by
  simpa only [abs_of_nonneg hc] using mul_inner_abs_le c hf hg

private lemma laxBilinFun_norm_le (p : DoublePorousParams) (V W : LaxSpace) :
    ‖laxBilinFun p V W‖ ≤
      (p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
        2 * |p.beta| + 2 * |p.b| + 2 * |p.d| + 2 * |p.alpha3| + 1) * ‖V‖ * ‖W‖ := by
  have hu : ‖h10DerivL V.u‖ ≤ ‖V‖ := by
    rw [h10DerivL_apply, h1DerivL_apply]
    exact (TauCeti.W1p.norm_gradient_le (V.u : H1Pi)).trans (LaxSpace.norm_u_le V)
  have wu : ‖h10DerivL W.u‖ ≤ ‖W‖ := by
    rw [h10DerivL_apply, h1DerivL_apply]
    exact (TauCeti.W1p.norm_gradient_le (W.u : H1Pi)).trans (LaxSpace.norm_u_le W)
  have hphi_v : ‖h1ValL (V.phi : H1Pi)‖ ≤ ‖V‖ := by
    rw [h1ValL_apply]
    exact (TauCeti.W1p.norm_value_le (V.phi : H1Pi)).trans (LaxSpace.norm_phi_le V)
  have wphi_v : ‖h1ValL (W.phi : H1Pi)‖ ≤ ‖W‖ := by
    rw [h1ValL_apply]
    exact (TauCeti.W1p.norm_value_le (W.phi : H1Pi)).trans (LaxSpace.norm_phi_le W)
  have hphi_d : ‖h1DerivL (V.phi : H1Pi)‖ ≤ ‖V‖ := by
    rw [h1DerivL_apply]
    exact (TauCeti.W1p.norm_gradient_le (V.phi : H1Pi)).trans (LaxSpace.norm_phi_le V)
  have wphi_d : ‖h1DerivL (W.phi : H1Pi)‖ ≤ ‖W‖ := by
    rw [h1DerivL_apply]
    exact (TauCeti.W1p.norm_gradient_le (W.phi : H1Pi)).trans (LaxSpace.norm_phi_le W)
  have hpsi_v : ‖h1ValL (V.psi : H1Pi)‖ ≤ ‖V‖ := by
    rw [h1ValL_apply]
    exact (TauCeti.W1p.norm_value_le (V.psi : H1Pi)).trans (LaxSpace.norm_psi_le V)
  have wpsi_v : ‖h1ValL (W.psi : H1Pi)‖ ≤ ‖W‖ := by
    rw [h1ValL_apply]
    exact (TauCeti.W1p.norm_value_le (W.psi : H1Pi)).trans (LaxSpace.norm_psi_le W)
  have hpsi_d : ‖h1DerivL (V.psi : H1Pi)‖ ≤ ‖V‖ := by
    rw [h1DerivL_apply]
    exact (TauCeti.W1p.norm_gradient_le (V.psi : H1Pi)).trans (LaxSpace.norm_psi_le V)
  have wpsi_d : ‖h1DerivL (W.psi : H1Pi)‖ ≤ ‖W‖ := by
    rw [h1DerivL_apply]
    exact (TauCeti.W1p.norm_gradient_le (W.psi : H1Pi)).trans (LaxSpace.norm_psi_le W)
  have htri : |laxBilinFun p V W| ≤
      (p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
        2 * |p.beta| + 2 * |p.b| + 2 * |p.d| + 2 * |p.alpha3|) * (‖V‖ * ‖W‖) := by
    dsimp only [laxBilinFun]
    refine (abs_sum13_le
      (mul_inner_abs_le_of_nonneg p.mu_pos.le hu wu)
      (mul_inner_abs_le p.b hphi_v wu)
      (mul_inner_abs_le p.d hpsi_v wu)
      (mul_inner_abs_le_of_nonneg p.alpha_pos.le hphi_d wphi_d)
      (mul_inner_abs_le p.beta hpsi_d wphi_d)
      (mul_inner_abs_le p.b hu wphi_v)
      (mul_inner_abs_le_of_nonneg p.alpha1_pos.le hphi_v wphi_v)
      (mul_inner_abs_le p.alpha3 hpsi_v wphi_v)
      (mul_inner_abs_le p.beta hphi_d wpsi_d)
      (mul_inner_abs_le_of_nonneg p.gamma_pos.le hpsi_d wpsi_d)
      (mul_inner_abs_le p.d hu wpsi_v)
      (mul_inner_abs_le p.alpha3 hphi_v wpsi_v)
      (mul_inner_abs_le_of_nonneg p.alpha2_pos.le hpsi_v wpsi_v)).trans_eq ?_
    ring
  rw [Real.norm_eq_abs]
  have hvw : 0 ≤ ‖V‖ * ‖W‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc |laxBilinFun p V W|
      ≤ (p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
          2 * |p.beta| + 2 * |p.b| + 2 * |p.d| + 2 * |p.alpha3|) * (‖V‖ * ‖W‖) := htri
    _ ≤ (p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
          2 * |p.beta| + 2 * |p.b| + 2 * |p.d| + 2 * |p.alpha3| + 1) * (‖V‖ * ‖W‖) :=
        mul_le_mul_of_nonneg_right (by linarith) hvw
    _ = (p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
          2 * |p.beta| + 2 * |p.b| + 2 * |p.d| + 2 * |p.alpha3| + 1) * ‖V‖ * ‖W‖ := by
        ring

private def laxBilin (p : DoublePorousParams) : LaxSpace →L[ℝ] LaxSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun V ↦
        { toFun := fun W ↦ laxBilinFun p V W
          map_add' := laxBilinFun_add_right p V
          map_smul' := fun r W ↦ laxBilinFun_smul_right p V r W }
      map_add' := fun V₁ V₂ ↦ by
        ext W
        exact laxBilinFun_add_left p V₁ V₂ W
      map_smul' := fun r V ↦ by
        ext W
        exact laxBilinFun_smul_left p r V W }
    (p.mu + p.alpha + p.gamma + p.alpha1 + p.alpha2 +
      2 * |p.beta| + 2 * |p.b| + 2 * |p.d| + 2 * |p.alpha3| + 1)
    (fun V W ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact laxBilinFun_norm_le p V W)

private lemma laxBilin_apply (p : DoublePorousParams) (V W : LaxSpace) :
    laxBilin p V W = laxBilinFun p V W := rfl

private lemma laxBilin_isCoercive (p : DoublePorousParams) : IsCoercive (laxBilin p) := by
  obtain ⟨c_low, _, hc_low, _, hbound⟩ := exists_energy_norm_bounds p
  refine ⟨c_low / 3, by positivity, fun V ↦ ?_⟩
  have h1 := (hbound (laxEmbed V)).1
  have h2 : laxBilin p V V = energyInner p (laxEmbed V) (laxEmbed V) := by
    rw [laxBilin_apply, laxBilinFun_self_eq_energyInner]
  have hV2 : ‖V‖ ^ 2 = ‖V.u‖ ^ 2 + ‖V.phi‖ ^ 2 + ‖V.psi‖ ^ 2 := LaxSpace.norm_sq_eq V
  have c1 : ‖V.u‖ ^ 2 ≤ ‖laxEmbed V‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have c2 : ‖V.phi‖ ^ 2 ≤ ‖laxEmbed V‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) 2
  have c3 : ‖V.psi‖ ^ 2 ≤ ‖laxEmbed V‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))) 2
  have h3 : ‖V‖ ^ 2 ≤ 3 * ‖laxEmbed V‖ ^ 2 := by
    linarith only [hV2, c1, c2, c3]
  have h4 : (c_low / 3) * (‖V‖ * ‖V‖) ≤ c_low * ‖laxEmbed V‖ ^ 2 := by
    have h4' : (c_low / 3) * ‖V‖ ^ 2 ≤ (c_low / 3) * (3 * ‖laxEmbed V‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    calc (c_low / 3) * (‖V‖ * ‖V‖) = (c_low / 3) * ‖V‖ ^ 2 := by ring
      _ ≤ (c_low / 3) * (3 * ‖laxEmbed V‖ ^ 2) := h4'
      _ = c_low * ‖laxEmbed V‖ ^ 2 := by ring
  linarith only [h1, h2, h4]

private def laxRHSFun (p : DoublePorousParams) (F : EnergyState p) (W : LaxSpace) : ℝ :=
  -p.rho * ⟪F.toProd.v, h10ValL W.u⟫_ℝ -
    ⟪p.kappa1 • (F.toProd.phiVel : L2Pi) + p.tau1 • h1ValL (F.toProd.phi : H1Pi) +
      p.tau2 • h1ValL (F.toProd.psi : H1Pi), h1ValL (W.phi : H1Pi)⟫_ℝ -
    ⟪p.kappa2 • (F.toProd.psiVel : L2Pi) + p.tau3 • h1ValL (F.toProd.phi : H1Pi) +
      p.tau4 • h1ValL (F.toProd.psi : H1Pi), h1ValL (W.psi : H1Pi)⟫_ℝ

private lemma laxRHSFun_add_right (p : DoublePorousParams) (F : EnergyState p)
    (W₁ W₂ : LaxSpace) :
    laxRHSFun p F (W₁ + W₂) = laxRHSFun p F W₁ + laxRHSFun p F W₂ := by
  dsimp only [laxRHSFun]
  simp only [LaxSpace.add_u, LaxSpace.add_phi, LaxSpace.add_psi, Submodule.coe_add,
    map_add, inner_add_right]
  ring

private lemma laxRHSFun_smul_right (p : DoublePorousParams) (F : EnergyState p) (r : ℝ)
    (W : LaxSpace) :
    laxRHSFun p F (r • W) = r * laxRHSFun p F W := by
  dsimp only [laxRHSFun]
  simp only [LaxSpace.smul_u, LaxSpace.smul_phi, LaxSpace.smul_psi, Submodule.coe_smul,
    map_smul, inner_smul_right]
  ring

private lemma laxRHSFun_add_left (p : DoublePorousParams) (F₁ F₂ : EnergyState p)
    (W : LaxSpace) :
    laxRHSFun p (F₁ + F₂) W = laxRHSFun p F₁ W + laxRHSFun p F₂ W := by
  dsimp only [laxRHSFun]
  simp only [EnergyState.toProd_add, EnergyProd.v_def, EnergyProd.phiVel_def, EnergyProd.phi_def,
    EnergyProd.psi_def, EnergyProd.psiVel_def, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
    map_add, smul_add, inner_add_left]
  ring

private lemma laxRHSFun_smul_left (p : DoublePorousParams) (r : ℝ) (F : EnergyState p)
    (W : LaxSpace) :
    laxRHSFun p (r • F) W = r * laxRHSFun p F W := by
  dsimp only [laxRHSFun]
  simp only [EnergyState.toProd_smul, EnergyProd.v_def, EnergyProd.phiVel_def, EnergyProd.phi_def,
    EnergyProd.psi_def, EnergyProd.psiVel_def, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
    map_smul, smul_comm _ r, ← smul_add, inner_smul_left, RCLike.conj_to_real]
  ring

private lemma laxRHSFun_norm_bound (p : DoublePorousParams) (F : EnergyState p) (W : LaxSpace) :
    ‖laxRHSFun p F W‖ ≤
      (p.rho * ‖F.toProd.v‖ +
        ‖p.kappa1 • (F.toProd.phiVel : L2Pi) + p.tau1 • h1ValL (F.toProd.phi : H1Pi) +
          p.tau2 • h1ValL (F.toProd.psi : H1Pi)‖ +
        ‖p.kappa2 • (F.toProd.psiVel : L2Pi) + p.tau3 • h1ValL (F.toProd.phi : H1Pi) +
          p.tau4 • h1ValL (F.toProd.psi : H1Pi)‖) * ‖W‖ := by
  have wu : ‖h10ValL W.u‖ ≤ ‖W‖ := by
    rw [h10ValL_apply, h1ValL_apply]
    exact (TauCeti.W1p.norm_value_le (W.u : H1Pi)).trans (LaxSpace.norm_u_le W)
  have wphi : ‖h1ValL (W.phi : H1Pi)‖ ≤ ‖W‖ := by
    rw [h1ValL_apply]
    exact (TauCeti.W1p.norm_value_le (W.phi : H1Pi)).trans (LaxSpace.norm_phi_le W)
  have wpsi : ‖h1ValL (W.psi : H1Pi)‖ ≤ ‖W‖ := by
    rw [h1ValL_apply]
    exact (TauCeti.W1p.norm_value_le (W.psi : H1Pi)).trans (LaxSpace.norm_psi_le W)
  set g1 : L2Pi := p.kappa1 • (F.toProd.phiVel : L2Pi) +
    p.tau1 • h1ValL (F.toProd.phi : H1Pi) + p.tau2 • h1ValL (F.toProd.psi : H1Pi)
  set g2 : L2Pi := p.kappa2 • (F.toProd.psiVel : L2Pi) +
    p.tau3 • h1ValL (F.toProd.phi : H1Pi) + p.tau4 • h1ValL (F.toProd.psi : H1Pi)
  have b1 : |(-p.rho) * ⟪F.toProd.v, h10ValL W.u⟫_ℝ| ≤ p.rho * ‖F.toProd.v‖ * ‖W‖ := by
    rw [abs_mul, abs_neg, abs_of_pos p.rho_pos]
    calc p.rho * |⟪F.toProd.v, h10ValL W.u⟫_ℝ|
        ≤ p.rho * (‖F.toProd.v‖ * ‖h10ValL W.u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) p.rho_pos.le
      _ ≤ p.rho * (‖F.toProd.v‖ * ‖W‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wu (norm_nonneg _)) p.rho_pos.le
      _ = p.rho * ‖F.toProd.v‖ * ‖W‖ := by ring
  have b2 : |⟪g1, h1ValL (W.phi : H1Pi)⟫_ℝ| ≤ ‖g1‖ * ‖W‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left wphi (norm_nonneg _))
  have b3 : |⟪g2, h1ValL (W.psi : H1Pi)⟫_ℝ| ≤ ‖g2‖ * ‖W‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left wpsi (norm_nonneg _))
  dsimp only [laxRHSFun]
  rw [Real.norm_eq_abs]
  have htri : |-p.rho * ⟪F.toProd.v, h10ValL W.u⟫_ℝ -
      ⟪g1, h1ValL (W.phi : H1Pi)⟫_ℝ -
      ⟪g2, h1ValL (W.psi : H1Pi)⟫_ℝ| ≤
    |-p.rho * ⟪F.toProd.v, h10ValL W.u⟫_ℝ| +
      |⟪g1, h1ValL (W.phi : H1Pi)⟫_ℝ| +
      |⟪g2, h1ValL (W.psi : H1Pi)⟫_ℝ| := by
    have h1 := abs_sub (-p.rho * ⟪F.toProd.v, h10ValL W.u⟫_ℝ -
        ⟪g1, h1ValL (W.phi : H1Pi)⟫_ℝ) (⟪g2, h1ValL (W.psi : H1Pi)⟫_ℝ)
    have h2 := abs_sub (-p.rho * ⟪F.toProd.v, h10ValL W.u⟫_ℝ)
        (⟪g1, h1ValL (W.phi : H1Pi)⟫_ℝ)
    linarith only [h1, h2]
  have hr : (p.rho * ‖F.toProd.v‖ + ‖g1‖ + ‖g2‖) * ‖W‖ =
      p.rho * ‖F.toProd.v‖ * ‖W‖ + ‖g1‖ * ‖W‖ + ‖g2‖ * ‖W‖ := by ring
  linarith only [htri, b1, b2, b3, hr]

private def laxRHS (p : DoublePorousParams) (F : EnergyState p) : StrongDual ℝ LaxSpace :=
  LinearMap.mkContinuous
    { toFun := laxRHSFun p F
      map_add' := laxRHSFun_add_right p F
      map_smul' := fun r W ↦ laxRHSFun_smul_right p F r W }
    (p.rho * ‖F.toProd.v‖ +
      ‖p.kappa1 • (F.toProd.phiVel : L2Pi) + p.tau1 • h1ValL (F.toProd.phi : H1Pi) +
        p.tau2 • h1ValL (F.toProd.psi : H1Pi)‖ +
      ‖p.kappa2 • (F.toProd.psiVel : L2Pi) + p.tau3 • h1ValL (F.toProd.phi : H1Pi) +
        p.tau4 • h1ValL (F.toProd.psi : H1Pi)‖)
    (fun W ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact laxRHSFun_norm_bound p F W)

private lemma laxRHS_apply (p : DoublePorousParams) (F : EnergyState p) (W : LaxSpace) :
    laxRHS p F W = laxRHSFun p F W := rfl

private lemma laxRHSFun_eq (p : DoublePorousParams) (F : EnergyState p) (W : LaxSpace) :
    laxRHSFun p F W =
      -(p.rho * ⟪F.toProd.v, h10ValL W.u⟫_ℝ) -
        (p.kappa1 * ⟪(F.toProd.phiVel : L2Pi), h1ValL (W.phi : H1Pi)⟫_ℝ +
          p.tau1 * ⟪h1ValL (F.toProd.phi : H1Pi), h1ValL (W.phi : H1Pi)⟫_ℝ +
          p.tau2 * ⟪h1ValL (F.toProd.psi : H1Pi), h1ValL (W.phi : H1Pi)⟫_ℝ) -
        (p.kappa2 * ⟪(F.toProd.psiVel : L2Pi), h1ValL (W.psi : H1Pi)⟫_ℝ +
          p.tau3 * ⟪h1ValL (F.toProd.phi : H1Pi), h1ValL (W.psi : H1Pi)⟫_ℝ +
          p.tau4 * ⟪h1ValL (F.toProd.psi : H1Pi), h1ValL (W.psi : H1Pi)⟫_ℝ) := by
  dsimp only [laxRHSFun]
  rw [neg_mul]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]

private lemma laxRHS_norm_le (p : DoublePorousParams) (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (heq : ∀ U : EnergyState p, ‖U.toProd‖ ≤ C₁ * ‖U‖) (F : EnergyState p) :
    ‖laxRHS p F‖ ≤
      ((p.rho + p.kappa1 + p.kappa2 + |p.tau1| + |p.tau2| + |p.tau3| + |p.tau4| + 1) * C₁) *
        ‖F‖ := by
  have hr := p.rho_pos.le
  have h2 : ‖laxRHS p F‖ ≤ p.rho * ‖F.toProd.v‖ +
      ‖p.kappa1 • (F.toProd.phiVel : L2Pi) + p.tau1 • h1ValL (F.toProd.phi : H1Pi) +
        p.tau2 • h1ValL (F.toProd.psi : H1Pi)‖ +
      ‖p.kappa2 • (F.toProd.psiVel : L2Pi) + p.tau3 • h1ValL (F.toProd.phi : H1Pi) +
        p.tau4 • h1ValL (F.toProd.psi : H1Pi)‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hv : ‖F.toProd.v‖ ≤ C₁ * ‖F‖ := by
    rw [EnergyProd.v_def]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (heq F)
  have hphiVel : ‖(F.toProd.phiVel : L2Pi)‖ ≤ C₁ * ‖F‖ := by
    rw [EnergyProd.phiVel_def]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans (heq F)
  have hpsiVel : ‖(F.toProd.psiVel : L2Pi)‖ ≤ C₁ * ‖F‖ := by
    rw [EnergyProd.psiVel_def]
    exact ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans (heq F)
  have hphi : ‖h1ValL (F.toProd.phi : H1Pi)‖ ≤ C₁ * ‖F‖ := by
    rw [h1ValL_apply, EnergyProd.phi_def]
    exact ((TauCeti.W1p.norm_value_le (F.toProd.2.2.1 : H1Pi)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans (heq F)
  have hpsi : ‖h1ValL (F.toProd.psi : H1Pi)‖ ≤ C₁ * ‖F‖ := by
    rw [h1ValL_apply, EnergyProd.psi_def]
    exact ((TauCeti.W1p.norm_value_le (F.toProd.2.2.2.2.1 : H1Pi)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans (heq F)
  have hg1 : ‖p.kappa1 • (F.toProd.phiVel : L2Pi) + p.tau1 • h1ValL (F.toProd.phi : H1Pi) +
      p.tau2 • h1ValL (F.toProd.psi : H1Pi)‖ ≤
      (p.kappa1 + |p.tau1| + |p.tau2|) * (C₁ * ‖F‖) := by
    calc ‖p.kappa1 • (F.toProd.phiVel : L2Pi) + p.tau1 • h1ValL (F.toProd.phi : H1Pi) +
          p.tau2 • h1ValL (F.toProd.psi : H1Pi)‖
        ≤ ‖p.kappa1 • (F.toProd.phiVel : L2Pi) + p.tau1 • h1ValL (F.toProd.phi : H1Pi)‖ +
          ‖p.tau2 • h1ValL (F.toProd.psi : H1Pi)‖ := norm_add_le _ _
      _ ≤ ‖p.kappa1 • (F.toProd.phiVel : L2Pi)‖ + ‖p.tau1 • h1ValL (F.toProd.phi : H1Pi)‖ +
          ‖p.tau2 • h1ValL (F.toProd.psi : H1Pi)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = p.kappa1 * ‖(F.toProd.phiVel : L2Pi)‖ + |p.tau1| * ‖h1ValL (F.toProd.phi : H1Pi)‖ +
          |p.tau2| * ‖h1ValL (F.toProd.psi : H1Pi)‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos p.kappa1_pos,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ p.kappa1 * (C₁ * ‖F‖) + |p.tau1| * (C₁ * ‖F‖) + |p.tau2| * (C₁ * ‖F‖) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hphiVel p.kappa1_pos.le)
              (mul_le_mul_of_nonneg_left hphi (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left hpsi (abs_nonneg _))
      _ = (p.kappa1 + |p.tau1| + |p.tau2|) * (C₁ * ‖F‖) := by ring
  have hg2 : ‖p.kappa2 • (F.toProd.psiVel : L2Pi) + p.tau3 • h1ValL (F.toProd.phi : H1Pi) +
      p.tau4 • h1ValL (F.toProd.psi : H1Pi)‖ ≤
      (p.kappa2 + |p.tau3| + |p.tau4|) * (C₁ * ‖F‖) := by
    calc ‖p.kappa2 • (F.toProd.psiVel : L2Pi) + p.tau3 • h1ValL (F.toProd.phi : H1Pi) +
          p.tau4 • h1ValL (F.toProd.psi : H1Pi)‖
        ≤ ‖p.kappa2 • (F.toProd.psiVel : L2Pi) + p.tau3 • h1ValL (F.toProd.phi : H1Pi)‖ +
          ‖p.tau4 • h1ValL (F.toProd.psi : H1Pi)‖ := norm_add_le _ _
      _ ≤ ‖p.kappa2 • (F.toProd.psiVel : L2Pi)‖ + ‖p.tau3 • h1ValL (F.toProd.phi : H1Pi)‖ +
          ‖p.tau4 • h1ValL (F.toProd.psi : H1Pi)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = p.kappa2 * ‖(F.toProd.psiVel : L2Pi)‖ + |p.tau3| * ‖h1ValL (F.toProd.phi : H1Pi)‖ +
          |p.tau4| * ‖h1ValL (F.toProd.psi : H1Pi)‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos p.kappa2_pos,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ p.kappa2 * (C₁ * ‖F‖) + |p.tau3| * (C₁ * ‖F‖) + |p.tau4| * (C₁ * ‖F‖) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hpsiVel p.kappa2_pos.le)
              (mul_le_mul_of_nonneg_left hphi (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left hpsi (abs_nonneg _))
      _ = (p.kappa2 + |p.tau3| + |p.tau4|) * (C₁ * ‖F‖) := by ring
  calc ‖laxRHS p F‖
      ≤ p.rho * ‖F.toProd.v‖ +
          ‖p.kappa1 • (F.toProd.phiVel : L2Pi) + p.tau1 • h1ValL (F.toProd.phi : H1Pi) +
            p.tau2 • h1ValL (F.toProd.psi : H1Pi)‖ +
          ‖p.kappa2 • (F.toProd.psiVel : L2Pi) + p.tau3 • h1ValL (F.toProd.phi : H1Pi) +
            p.tau4 • h1ValL (F.toProd.psi : H1Pi)‖ := h2
    _ ≤ p.rho * (C₁ * ‖F‖) + (p.kappa1 + |p.tau1| + |p.tau2|) * (C₁ * ‖F‖) +
          (p.kappa2 + |p.tau3| + |p.tau4|) * (C₁ * ‖F‖) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv p.rho_pos.le) hg1) hg2
    _ = ((p.rho + p.kappa1 + p.kappa2 + |p.tau1| + |p.tau2| + |p.tau3| + |p.tau4|) * C₁) *
          ‖F‖ := by ring
    _ ≤ ((p.rho + p.kappa1 + p.kappa2 + |p.tau1| + |p.tau2| + |p.tau3| + |p.tau4| + 1) * C₁) *
          ‖F‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg F)
        linarith only [hC₁]

private lemma laxRHS_add (p : DoublePorousParams) (F₁ F₂ : EnergyState p) :
    laxRHS p (F₁ + F₂) = laxRHS p F₁ + laxRHS p F₂ := by
  ext W
  rw [add_apply, laxRHS_apply, laxRHS_apply, laxRHS_apply]
  exact laxRHSFun_add_left p F₁ F₂ W

private lemma laxRHS_smul (p : DoublePorousParams) (r : ℝ) (F : EnergyState p) :
    laxRHS p (r • F) = r • laxRHS p F := by
  ext W
  rw [smul_apply, smul_eq_mul, laxRHS_apply, laxRHS_apply]
  exact laxRHSFun_smul_left p r F W

private lemma laxRHS_linear_aux (p : DoublePorousParams) (C₁ : ℝ) (hC₁ : 0 < C₁)
    (heq : ∀ U : EnergyState p, ‖U.toProd‖ ≤ C₁ * ‖U‖) :
    ∃ Lmap : EnergyState p →L[ℝ] StrongDual ℝ LaxSpace, ∀ F, Lmap F = laxRHS p F := by
  let Ctot : ℝ :=
    (p.rho + p.kappa1 + p.kappa2 + |p.tau1| + |p.tau2| + |p.tau3| + |p.tau4| + 1) * C₁
  refine ⟨LinearMap.mkContinuous
    { toFun := laxRHS p
      map_add' := laxRHS_add p
      map_smul' := laxRHS_smul p }
    Ctot
    (fun F ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact laxRHS_norm_le p C₁ hC₁.le heq F), fun _ ↦ rfl⟩

private lemma laxRHS_linear (p : DoublePorousParams) :
    ∃ Lmap : EnergyState p →L[ℝ] StrongDual ℝ LaxSpace, ∀ F, Lmap F = laxRHS p F :=
  (EnergyState.exists_norm_equiv p).elim fun C₁ h₁ ↦
    h₁.elim fun _ h₂ ↦ laxRHS_linear_aux p C₁ h₂.1 fun U ↦ (h₂.2.2 U).1

private lemma lax_solution_weak_u (p : DoublePorousParams) (F : EnergyState p)
    (V : LaxSpace) (hvar : ∀ W : LaxSpace, laxBilin p V W = laxRHS p F W)
    (u_star : H10Pi) :
    ∫ x in (0 : ℝ)..Real.pi,
        h1DerivL (V.u : H1Pi) x * h10DerivL u_star x =
      -∫ x in (0 : ℝ)..Real.pi,
        ((1 / p.mu) • (p.rho • F.toProd.v - p.b • h1DerivL (V.phi : H1Pi) -
          p.d • h1DerivL (V.psi : H1Pi))) x * h10ValL u_star x := by
  have hv1 := hvar ⟨u_star, 0, 0⟩
  rw [laxBilin_apply, laxRHS_apply] at hv1
  dsimp only [laxBilinFun, laxRHSFun] at hv1
  simp only [Submodule.coe_zero, map_zero, inner_zero_right, mul_zero, add_zero, sub_zero] at hv1
  have hibp1 : ⟪h1ValL (V.phi : H1Pi), h10DerivL u_star⟫_ℝ =
      -⟪h1DerivL (V.phi : H1Pi), h10ValL u_star⟫_ℝ := by
    rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral,
      integral_H1_mul_H10_deriv_eq_neg (V.phi : H1Pi) u_star]
  have hibp2 : ⟪h1ValL (V.psi : H1Pi), h10DerivL u_star⟫_ℝ =
      -⟪h1DerivL (V.psi : H1Pi), h10ValL u_star⟫_ℝ := by
    rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral,
      integral_H1_mul_H10_deriv_eq_neg (V.psi : H1Pi) u_star]
  rw [hibp1, hibp2] at hv1
  have hmu : p.mu ≠ 0 := p.mu_pos.ne'
  rw [← inner_L2Pi_eq_integral, ← inner_L2Pi_eq_integral]
  simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real, ← h10DerivL_apply]
  have hmul : p.mu * ⟪h10DerivL V.u, h10DerivL u_star⟫_ℝ =
      -p.rho * ⟪F.toProd.v, h10ValL u_star⟫_ℝ +
        p.b * ⟪h1DerivL (V.phi : H1Pi), h10ValL u_star⟫_ℝ +
        p.d * ⟪h1DerivL (V.psi : H1Pi), h10ValL u_star⟫_ℝ := by
    linarith only [hv1]
  apply mul_left_cancel₀ hmu
  calc p.mu * ⟪h10DerivL V.u, h10DerivL u_star⟫_ℝ
      = -p.rho * ⟪F.toProd.v, h10ValL u_star⟫_ℝ +
          p.b * ⟪h1DerivL (V.phi : H1Pi), h10ValL u_star⟫_ℝ +
          p.d * ⟪h1DerivL (V.psi : H1Pi), h10ValL u_star⟫_ℝ := hmul
    _ = p.mu * -((1 / p.mu) * (p.rho * ⟪F.toProd.v, h10ValL u_star⟫_ℝ -
          p.b * ⟪h1DerivL (V.phi : H1Pi), h10ValL u_star⟫_ℝ -
          p.d * ⟪h1DerivL (V.psi : H1Pi), h10ValL u_star⟫_ℝ)) := by
        field_simp; ring

private lemma lax_solution_weak_c1 (p : DoublePorousParams) (F : EnergyState p)
    (V : LaxSpace) (hvar : ∀ W : LaxSpace, laxBilin p V W = laxRHS p F W)
    (G1 : L2Pi)
    (hG1 : G1 = p.kappa1 • (F.toProd.phiVel : L2Pi) + p.tau1 • h1ValL (F.toProd.phi : H1Pi) +
      p.tau2 • h1ValL (F.toProd.psi : H1Pi) + p.b • h10DerivL V.u +
      p.alpha1 • h1ValL (V.phi : H1Pi) +
      p.alpha3 • h1ValL (V.psi : H1Pi))
    (phi_star : H1StarPi) :
    ∫ x in (0 : ℝ)..Real.pi,
        h1DerivL ((p.alpha • V.phi + p.beta • V.psi : H1StarPi) : H1Pi) x *
          h1DerivL (phi_star : H1Pi) x =
      -∫ x in (0 : ℝ)..Real.pi, G1 x * h1ValL (phi_star : H1Pi) x := by
  have hv2 := hvar ⟨0, phi_star, 0⟩
  rw [laxBilin_apply, laxRHS_apply] at hv2
  dsimp only [laxBilinFun, laxRHSFun] at hv2
  simp only [Submodule.coe_zero, map_zero, inner_zero_right, mul_zero,
    add_zero, zero_add, sub_zero] at hv2
  rw [← inner_L2Pi_eq_integral, ← inner_L2Pi_eq_integral, hG1]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real] at hv2 ⊢
  linarith only [hv2]

private lemma lax_solution_weak_c2 (p : DoublePorousParams) (F : EnergyState p)
    (V : LaxSpace) (hvar : ∀ W : LaxSpace, laxBilin p V W = laxRHS p F W)
    (G2 : L2Pi)
    (hG2 : G2 = p.kappa2 • (F.toProd.psiVel : L2Pi) + p.tau3 • h1ValL (F.toProd.phi : H1Pi) +
      p.tau4 • h1ValL (F.toProd.psi : H1Pi) + p.d • h10DerivL V.u +
      p.alpha3 • h1ValL (V.phi : H1Pi) +
      p.alpha2 • h1ValL (V.psi : H1Pi))
    (psi_star : H1StarPi) :
    ∫ x in (0 : ℝ)..Real.pi,
        h1DerivL ((p.beta • V.phi + p.gamma • V.psi : H1StarPi) : H1Pi) x *
          h1DerivL (psi_star : H1Pi) x =
      -∫ x in (0 : ℝ)..Real.pi, G2 x * h1ValL (psi_star : H1Pi) x := by
  have hv3 := hvar ⟨0, 0, psi_star⟩
  rw [laxBilin_apply, laxRHS_apply] at hv3
  dsimp only [laxBilinFun, laxRHSFun] at hv3
  simp only [Submodule.coe_zero, map_zero, inner_zero_right, mul_zero,
    add_zero, zero_add, sub_zero] at hv3
  rw [← inner_L2Pi_eq_integral, ← inner_L2Pi_eq_integral, hG2]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real] at hv3 ⊢
  linarith only [hv3]

private lemma cramer_first {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b g det : ℝ} (hdet : det ≠ 0) (hdet_eq : det = a * g - b ^ 2) (x y : E) :
    (1 / det) • (g • (a • x + b • y) - b • (b • x + g • y)) = x := by
  have h1 : g • (a • x + b • y) - b • (b • x + g • y) = det • x := by
    have hcoeff : g * a - b * b = det := by linarith only [hdet_eq, sq b, mul_comm g a]
    have hx : g • (a • x + b • y) - b • (b • x + g • y) = (g * a - b * b) • x := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm b g]
      module
    rw [hx, hcoeff]
  rw [h1, smul_smul, one_div_mul_cancel hdet, one_smul]

private lemma cramer_second {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b g det : ℝ} (hdet : det ≠ 0) (hdet_eq : det = a * g - b ^ 2) (x y : E) :
    (1 / det) • (-b • (a • x + b • y) + a • (b • x + g • y)) = y := by
  have h1 : (-b) • (a • x + b • y) + a • (b • x + g • y) = det • y := by
    have hcoeff : a * g - b * b = det := by linarith only [hdet_eq, sq b]
    have hy : (-b) • (a • x + b • y) + a • (b • x + g • y) = (a * g - b * b) • y := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        show (-b) * a = -(a * b) from by ring]
      module
    rw [hy, hcoeff]
  rw [h1, smul_smul, one_div_mul_cancel hdet, one_smul]

private lemma cramer_inv_first {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b g det : ℝ} (hdet : det ≠ 0) (hdet_eq : det = a * g - b ^ 2) (x y : E) :
    a • ((1 / det) • (g • x - b • y)) + b • ((1 / det) • (-b • x + a • y)) = x := by
  have h1 : a • (g • x - b • y) + b • ((-b) • x + a • y) = det • x := by
    have hcoeff : a * g - b * b = det := by linarith only [hdet_eq, sq b]
    have hx : a • (g • x - b • y) + b • ((-b) • x + a • y) = (a * g - b * b) • x := by
      rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm b a]
      module
    rw [hx, hcoeff]
  rw [smul_comm a (1 / det), smul_comm b (1 / det), ← smul_add, h1, smul_smul,
    one_div_mul_cancel hdet, one_smul]

private lemma cramer_inv_second {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b g det : ℝ} (hdet : det ≠ 0) (hdet_eq : det = a * g - b ^ 2) (x y : E) :
    b • ((1 / det) • (g • x - b • y)) + g • ((1 / det) • (-b • x + a • y)) = y := by
  have h1 : b • (g • x - b • y) + g • ((-b) • x + a • y) = det • y := by
    have hcoeff : a * g - b * b = det := by linarith only [hdet_eq, sq b]
    have hy : b • (g • x - b • y) + g • ((-b) • x + a • y) = (a * g - b * b) • y := by
      rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        show g * -b = -(b * g) from by ring, mul_comm g a]
      module
    rw [hy, hcoeff]
  rw [smul_comm b (1 / det), smul_comm g (1 / det), ← smul_add, h1, smul_smul,
    one_div_mul_cancel hdet, one_smul]

private lemma solve_porous_pair (p : DoublePorousParams) (φ ψ : H1StarPi) (G1 G2 : L2StarPi)
    (hweak1 : ∀ phi_star : H1StarPi,
      ∫ x in (0 : ℝ)..Real.pi,
          h1DerivL ((p.alpha • φ + p.beta • ψ : H1StarPi) : H1Pi) x *
            h1DerivL (phi_star : H1Pi) x =
        -∫ x in (0 : ℝ)..Real.pi, (G1 : L2Pi) x * h1ValL (phi_star : H1Pi) x)
    (hweak2 : ∀ psi_star : H1StarPi,
      ∫ x in (0 : ℝ)..Real.pi,
          h1DerivL ((p.beta • φ + p.gamma • ψ : H1StarPi) : H1Pi) x *
            h1DerivL (psi_star : H1Pi) x =
        -∫ x in (0 : ℝ)..Real.pi, (G2 : L2Pi) x * h1ValL (psi_star : H1Pi) x) :
    ∃ phi2 psi2 : H2StarPi,
      h2LowerL (phi2 : H2Pi) = (φ : H1Pi) ∧
      h2LowerL (psi2 : H2Pi) = (ψ : H1Pi) ∧
      p.alpha • h2Deriv2L (phi2 : H2Pi) + p.beta • h2Deriv2L (psi2 : H2Pi) = (G1 : L2Pi) ∧
      p.beta • h2Deriv2L (phi2 : H2Pi) + p.gamma • h2Deriv2L (psi2 : H2Pi) = (G2 : L2Pi) := by
  obtain ⟨w1, hw1_low, hw1_d2⟩ :=
    mem_h2StarSubmodule_of_weak_neumann (p.alpha • φ + p.beta • ψ) G1 hweak1
  obtain ⟨w2, hw2_low, hw2_d2⟩ :=
    mem_h2StarSubmodule_of_weak_neumann (p.beta • φ + p.gamma • ψ) G2 hweak2
  set det : ℝ := p.alpha * p.gamma - p.beta ^ 2
  have hdet : det ≠ 0 := p.minor_alpha_gamma.ne'
  let phi2 : H2StarPi := (1 / det) • (p.gamma • w1 - p.beta • w2)
  let psi2 : H2StarPi := (1 / det) • (-p.beta • w1 + p.alpha • w2)
  refine ⟨phi2, psi2, ?_, ?_, ?_, ?_⟩
  · dsimp only [phi2]
    simp only [Submodule.coe_smul, Submodule.coe_sub, map_smul, map_sub, hw1_low, hw2_low,
      Submodule.coe_add]
    exact cramer_first hdet rfl (φ : H1Pi) (ψ : H1Pi)
  · dsimp only [psi2]
    simp only [Submodule.coe_smul, Submodule.coe_add, map_smul, map_add, hw1_low, hw2_low]
    exact cramer_second hdet rfl (φ : H1Pi) (ψ : H1Pi)
  · dsimp only [phi2, psi2]
    simp only [Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_add,
      map_smul, map_sub, map_add, hw1_d2, hw2_d2]
    exact cramer_inv_first hdet rfl (G1 : L2Pi) (G2 : L2Pi)
  · dsimp only [phi2, psi2]
    simp only [Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_add,
      map_smul, map_sub, map_add, hw1_d2, hw2_d2]
    exact cramer_inv_second hdet rfl (G1 : L2Pi) (G2 : L2Pi)

private lemma elim_linear_v {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r m : ℝ} (hr : r ≠ 0) (hm : m ≠ 0) (v p1 p2 : E) :
    (1 / r) • (m • ((1 / m) • (r • v - p1 - p2)) + p1 + p2) = v := by
  rw [smul_smul, mul_one_div_cancel hm, one_smul]
  have h : r • v - p1 - p2 + p1 + p2 = r • v := by abel
  rw [h, smul_smul, one_div_mul_cancel hr, one_smul]

private lemma elim_linear_k {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℝ} (hk : k ≠ 0) (v t1 t2 b1 a1 a3 : E) :
    (1 / k) • ((k • v + t1 + t2 + b1 + a1 + a3) - b1 - a1 - a3 - t1 - t2) = v := by
  have hsub : (k • v + t1 + t2 + b1 + a1 + a3) - b1 - a1 - a3 - t1 - t2 = k • v := by abel
  rw [hsub, smul_smul, one_div_mul_cancel hk, one_smul]

private lemma energyProd_ext {P Q : EnergyProd}
    (hu : P.u = Q.u) (hv : P.v = Q.v) (hphi : P.phi = Q.phi)
    (hphiVel : (P.phiVel : L2Pi) = (Q.phiVel : L2Pi))
    (hpsi : P.psi = Q.psi)
    (hpsiVel : (P.psiVel : L2Pi) = (Q.psiVel : L2Pi)) : P = Q := by
  simp only [EnergyProd.u_def, EnergyProd.v_def, EnergyProd.phi_def,
    EnergyProd.phiVel_def, EnergyProd.psi_def, EnergyProd.psiVel_def]
    at hu hv hphi hphiVel hpsi hpsiVel
  exact Prod.ext hu (Prod.ext hv (Prod.ext hphi
    (Prod.ext (Subtype.ext hphiVel) (Prod.ext hpsi (Subtype.ext hpsiVel)))))

/-- Elliptic regularity and Lax–Milgram surjectivity for `𝒜 U = F` (`\label{b}`, lines 643–818). -/
theorem exists_doublePorousOperator_eq (p : DoublePorousParams) (F : EnergyState p) :
    ∃ U : (doublePorousOperator p).domain, doublePorousOperator p U = F := by
  let V : LaxSpace := (laxBilin_isCoercive p).solutionOfFunctional (laxRHS p F)
  have hvar : ∀ W : LaxSpace, laxBilin p V W = laxRHS p F W :=
    (laxBilin_isCoercive p).apply_solutionOfFunctional_eq (laxRHS p F)
  let u : H10Pi := V.u
  let φ : H1StarPi := V.phi
  let ψ : H1StarPi := V.psi
  let fu : L2Pi := (1 / p.mu) • (p.rho • F.toProd.v -
    p.b • h1DerivL (φ : H1Pi) - p.d • h1DerivL (ψ : H1Pi))
  obtain ⟨u2_raw, hu2_low, hu2_d2⟩ :=
    exists_H2Pi_of_weak_poisson (u : H1Pi) fu (lax_solution_weak_u p F V hvar)
  let u2 : H2DirichletPi := ⟨u2_raw, (mem_h2DirichletSubmodule_iff u2_raw).mpr (by
    rw [hu2_low]
    exact u.2)⟩
  let g1 : L2Pi := p.kappa1 • (F.toProd.phiVel : L2Pi) +
    p.tau1 • h1ValL (F.toProd.phi : H1Pi) + p.tau2 • h1ValL (F.toProd.psi : H1Pi)
  let g2 : L2Pi := p.kappa2 • (F.toProd.psiVel : L2Pi) +
    p.tau3 • h1ValL (F.toProd.phi : H1Pi) + p.tau4 • h1ValL (F.toProd.psi : H1Pi)
  have hphiVel_m : ∫ x in (0 : ℝ)..Real.pi, (F.toProd.phiVel : L2Pi) x = 0 :=
    (mem_l2StarSubmodule_iff _).mp F.toProd.phiVel.2
  have hpsiVel_m : ∫ x in (0 : ℝ)..Real.pi, (F.toProd.psiVel : L2Pi) x = 0 :=
    (mem_l2StarSubmodule_iff _).mp F.toProd.psiVel.2
  have hphiF_m : ∫ x in (0 : ℝ)..Real.pi, h1ValL (F.toProd.phi : H1Pi) x = 0 :=
    (mem_h1StarSubmodule_iff _).mp F.toProd.phi.2
  have hpsiF_m : ∫ x in (0 : ℝ)..Real.pi, h1ValL (F.toProd.psi : H1Pi) x = 0 :=
    (mem_h1StarSubmodule_iff _).mp F.toProd.psi.2
  have hphi_m : ∫ x in (0 : ℝ)..Real.pi, h1ValL (φ : H1Pi) x = 0 :=
    (mem_h1StarSubmodule_iff _).mp φ.2
  have hpsi_m : ∫ x in (0 : ℝ)..Real.pi, h1ValL (ψ : H1Pi) x = 0 :=
    (mem_h1StarSubmodule_iff _).mp ψ.2
  let G1 : L2StarPi := ⟨g1 + p.b • h10DerivL u +
    p.alpha1 • h1ValL (φ : H1Pi) + p.alpha3 • h1ValL (ψ : H1Pi), by
    rw [mem_l2StarSubmodule_iff, ← integralL2PiL_apply]
    dsimp only [g1]
    simp only [map_add, map_smul, integralL2PiL_apply, integral_h10DerivL_eq_zero,
      hphiVel_m, hphiF_m, hpsiF_m, hphi_m, hpsi_m, smul_zero, add_zero]⟩
  let G2 : L2StarPi := ⟨g2 + p.d • h10DerivL u +
    p.alpha3 • h1ValL (φ : H1Pi) + p.alpha2 • h1ValL (ψ : H1Pi), by
    rw [mem_l2StarSubmodule_iff, ← integralL2PiL_apply]
    dsimp only [g2]
    simp only [map_add, map_smul, integralL2PiL_apply, integral_h10DerivL_eq_zero,
      hpsiVel_m, hphiF_m, hpsiF_m, hphi_m, hpsi_m, smul_zero, add_zero]⟩
  obtain ⟨phi2, psi2, hphi2_low, hpsi2_low, hphi2_d2, hpsi2_d2⟩ := solve_porous_pair p φ ψ G1 G2
    (lax_solution_weak_c1 p F V hvar (G1 : L2Pi) rfl)
    (lax_solution_weak_c2 p F V hvar (G2 : L2Pi) rfl)
  let d : OperatorDomainData :=
    (u2, F.toProd.u, phi2, F.toProd.phi, psi2, F.toProd.psi)
  refine ⟨operatorDomainMk p d, ?_⟩
  rw [doublePorousOperator_apply_domainLift]
  apply EnergyState.ext
  refine energyProd_ext ?_ ?_ ?_ ?_ ?_ ?_
  · rw [operatorFormula_u]
  · rw [operatorFormula_v]
    simp only [d, u2, hu2_d2, hphi2_low, hpsi2_low, fu]
    exact elim_linear_v p.rho_pos.ne' p.mu_pos.ne' F.toProd.v _ _
  · rw [operatorFormula_phi]
  · rw [operatorFormula_phiVel]
    have hu_eq : h2DirichletToH10L u2 = u := Subtype.ext ((h2DirichletToH10L_coe u2).trans hu2_low)
    simp only [d]
    rw [hu_eq, hphi2_low, hpsi2_low, hphi2_d2]
    exact elim_linear_k p.kappa1_pos.ne' (F.toProd.phiVel : L2Pi) _ _ _ _ _
  · rw [operatorFormula_psi]
  · rw [operatorFormula_psiVel]
    have hu_eq : h2DirichletToH10L u2 = u := Subtype.ext ((h2DirichletToH10L_coe u2).trans hu2_low)
    simp only [d]
    rw [hu_eq, hphi2_low, hpsi2_low, hpsi2_d2]
    exact elim_linear_k p.kappa2_pos.ne' (F.toProd.psiVel : L2Pi) _ _ _ _ _

/-- Elliptic regularity and Lax–Milgram surjectivity (`\label{d}`,
lines 643–818): for every `F ∈ ℋ`, there exists `U ∈ D(𝒜)` with `- 𝒜 U = F`. -/
theorem exists_neg_doublePorousOperator_eq (p : DoublePorousParams) (F : EnergyState p) :
    ∃ U : (doublePorousOperator p).domain, -(doublePorousOperator p U) = F := by
  obtain ⟨U, hU⟩ := exists_doublePorousOperator_eq p (-F)
  exact ⟨U, by rw [hU, neg_neg]⟩

private lemma smul_eq_zero_of_inv_smul_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : c ≠ 0) {x : E} (h : (1 / c) • x = 0) : x = 0 := by
  rw [← one_smul ℝ x, ← mul_one_div_cancel hc, mul_smul, h, smul_zero]

private lemma energyState_zero_u (p : DoublePorousParams) :
    (0 : EnergyState p).toProd.u = 0 := by simp

private lemma energyState_zero_v (p : DoublePorousParams) :
    (0 : EnergyState p).toProd.v = 0 := by simp

private lemma energyState_zero_phi (p : DoublePorousParams) :
    (0 : EnergyState p).toProd.phi = 0 := by simp

private lemma energyState_zero_phiVel (p : DoublePorousParams) :
    (0 : EnergyState p).toProd.phiVel = 0 := by simp

private lemma energyState_zero_psi (p : DoublePorousParams) :
    (0 : EnergyState p).toProd.psi = 0 := by simp

private lemma energyState_zero_psiVel (p : DoublePorousParams) :
    (0 : EnergyState p).toProd.psiVel = 0 := by simp

private lemma ibp_h2Dirichlet_h10 (u2 : H2DirichletPi) (v : H10Pi) :
    ⟪h2Deriv2L (u2 : H2Pi), h10ValL v⟫_ℝ = -⟪h10DerivL (h2DirichletToH10L u2), h10DerivL v⟫_ℝ := by
  have hu2_deriv : h10DerivL (h2DirichletToH10L u2) = h1DerivL (h2LowerL (u2 : H2Pi)) := by
    rw [h10DerivL_apply]
    exact congrArg h1DerivL (h2DirichletToH10L_coe u2)
  rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral,
    integral_H2_deriv2_mul_H10_eq_neg (u2 : H2Pi) v, hu2_deriv]

private lemma ibp_h2Star_h1 (phi2 : H2StarPi) (v : H1Pi) :
    ⟪h2Deriv2L (phi2 : H2Pi), h1ValL v⟫_ℝ =
      -⟪h1DerivL (h2LowerL (phi2 : H2Pi)), h1DerivL v⟫_ℝ := by
  rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral, integral_H2Star_deriv2_mul_H1_eq_neg phi2 v]

private lemma ibp_h1_h10Deriv (phi : H1Pi) (v : H10Pi) :
    ⟪h1DerivL phi, h10ValL v⟫_ℝ = -⟪h1ValL phi, h10DerivL v⟫_ℝ := by
  rw [inner_L2Pi_eq_integral, inner_L2Pi_eq_integral]
  have hibp := integral_H1_mul_H10_deriv_eq_neg phi v
  linarith only [hibp]

private lemma mul_ibp_h2Dirichlet (c : ℝ) (u2 : H2DirichletPi) (v : H10Pi) :
    c * ⟪h2Deriv2L (u2 : H2Pi), h10ValL v⟫_ℝ =
      -(c * ⟪h10DerivL (h2DirichletToH10L u2), h10DerivL v⟫_ℝ) := by
  rw [ibp_h2Dirichlet_h10, mul_neg]

private lemma mul_ibp_h1_h10Deriv (c : ℝ) (phi : H1Pi) (v : H10Pi) :
    c * ⟪h1DerivL phi, h10ValL v⟫_ℝ = -(c * ⟪h1ValL phi, h10DerivL v⟫_ℝ) := by
  rw [ibp_h1_h10Deriv, mul_neg]

private lemma mul_ibp_h2Star (c : ℝ) (phi2 : H2StarPi) (v : H1Pi) :
    c * ⟪h2Deriv2L (phi2 : H2Pi), h1ValL v⟫_ℝ =
      -(c * ⟪h1DerivL (h2LowerL (phi2 : H2Pi)), h1DerivL v⟫_ℝ) := by
  rw [ibp_h2Star_h1, mul_neg]

private lemma laxBilinFun_of_coe (p : DoublePorousParams) {u : H10Pi}
    {φ₁ ψ₁ : H1StarPi} {φ₂ ψ₂ : H1Pi} (hφ : (φ₁ : H1Pi) = φ₂) (hψ : (ψ₁ : H1Pi) = ψ₂)
    (W : LaxSpace) :
    laxBilinFun p ⟨u, φ₁, ψ₁⟩ W =
      p.mu * ⟪h10DerivL u, h10DerivL W.u⟫_ℝ +
        p.b * ⟪h1ValL φ₂, h10DerivL W.u⟫_ℝ +
        p.d * ⟪h1ValL ψ₂, h10DerivL W.u⟫_ℝ +
        p.alpha * ⟪h1DerivL φ₂, h1DerivL (W.phi : H1Pi)⟫_ℝ +
        p.beta * ⟪h1DerivL ψ₂, h1DerivL (W.phi : H1Pi)⟫_ℝ +
        p.b * ⟪h10DerivL u, h1ValL (W.phi : H1Pi)⟫_ℝ +
        p.alpha1 * ⟪h1ValL φ₂, h1ValL (W.phi : H1Pi)⟫_ℝ +
        p.alpha3 * ⟪h1ValL ψ₂, h1ValL (W.phi : H1Pi)⟫_ℝ +
        p.beta * ⟪h1DerivL φ₂, h1DerivL (W.psi : H1Pi)⟫_ℝ +
        p.gamma * ⟪h1DerivL ψ₂, h1DerivL (W.psi : H1Pi)⟫_ℝ +
        p.d * ⟪h10DerivL u, h1ValL (W.psi : H1Pi)⟫_ℝ +
        p.alpha3 * ⟪h1ValL φ₂, h1ValL (W.psi : H1Pi)⟫_ℝ +
        p.alpha2 * ⟪h1ValL ψ₂, h1ValL (W.psi : H1Pi)⟫_ℝ := by
  dsimp only [laxBilinFun]
  rw [hφ, hψ]

private lemma laxBilinFun_self_of_coe (p : DoublePorousParams) {u : H10Pi}
    {φ₁ ψ₁ : H1StarPi} {φ₂ ψ₂ : H1Pi} (hφ : (φ₁ : H1Pi) = φ₂) (hψ : (ψ₁ : H1Pi) = ψ₂) :
    laxBilinFun p ⟨u, φ₁, ψ₁⟩ ⟨u, φ₁, ψ₁⟩ =
      p.mu * ⟪h10DerivL u, h10DerivL u⟫_ℝ +
        p.b * ⟪h1ValL φ₂, h10DerivL u⟫_ℝ +
        p.d * ⟪h1ValL ψ₂, h10DerivL u⟫_ℝ +
        p.alpha * ⟪h1DerivL φ₂, h1DerivL φ₂⟫_ℝ +
        p.beta * ⟪h1DerivL ψ₂, h1DerivL φ₂⟫_ℝ +
        p.b * ⟪h10DerivL u, h1ValL φ₂⟫_ℝ +
        p.alpha1 * ⟪h1ValL φ₂, h1ValL φ₂⟫_ℝ +
        p.alpha3 * ⟪h1ValL ψ₂, h1ValL φ₂⟫_ℝ +
        p.beta * ⟪h1DerivL φ₂, h1DerivL ψ₂⟫_ℝ +
        p.gamma * ⟪h1DerivL ψ₂, h1DerivL ψ₂⟫_ℝ +
        p.d * ⟪h10DerivL u, h1ValL ψ₂⟫_ℝ +
        p.alpha3 * ⟪h1ValL φ₂, h1ValL ψ₂⟫_ℝ +
        p.alpha2 * ⟪h1ValL ψ₂, h1ValL ψ₂⟫_ℝ := by
  dsimp only [laxBilinFun]
  rw [hφ, hψ]

private lemma ker_neg_lax_eq_zero (p : DoublePorousParams)
    (u2 : H2DirichletPi) (phi2 psi2 : H2StarPi)
    (heq1 : p.mu • h2Deriv2L (u2 : H2Pi) +
      p.b • h1DerivL (h2LowerL (phi2 : H2Pi)) +
      p.d • h1DerivL (h2LowerL (psi2 : H2Pi)) = 0)
    (heq2 : p.alpha • h2Deriv2L (phi2 : H2Pi) + p.beta • h2Deriv2L (psi2 : H2Pi) -
      p.b • h10DerivL (h2DirichletToH10L u2) -
      p.alpha1 • h1ValL (h2LowerL (phi2 : H2Pi)) -
      p.alpha3 • h1ValL (h2LowerL (psi2 : H2Pi)) = 0)
    (heq3 : p.beta • h2Deriv2L (phi2 : H2Pi) + p.gamma • h2Deriv2L (psi2 : H2Pi) -
      p.d • h10DerivL (h2DirichletToH10L u2) -
      p.alpha3 • h1ValL (h2LowerL (phi2 : H2Pi)) -
      p.alpha2 • h1ValL (h2LowerL (psi2 : H2Pi)) = 0) :
    u2 = 0 ∧ phi2 = 0 ∧ psi2 = 0 := by
  let V : LaxSpace := ⟨h2DirichletToH10L u2, h2StarToH1StarL phi2, h2StarToH1StarL psi2⟩
  have hip1 : ⟪p.mu • h2Deriv2L (u2 : H2Pi) +
      p.b • h1DerivL (h2LowerL (phi2 : H2Pi)) +
      p.d • h1DerivL (h2LowerL (psi2 : H2Pi)), h10ValL (h2DirichletToH10L u2)⟫_ℝ = 0 := by
    rw [heq1, inner_zero_left]
  have hip2 : ⟪p.alpha • h2Deriv2L (phi2 : H2Pi) + p.beta • h2Deriv2L (psi2 : H2Pi) -
      p.b • h10DerivL (h2DirichletToH10L u2) -
      p.alpha1 • h1ValL (h2LowerL (phi2 : H2Pi)) -
      p.alpha3 • h1ValL (h2LowerL (psi2 : H2Pi)), h1ValL (h2LowerL (phi2 : H2Pi))⟫_ℝ = 0 := by
    rw [heq2, inner_zero_left]
  have hip3 : ⟪p.beta • h2Deriv2L (phi2 : H2Pi) + p.gamma • h2Deriv2L (psi2 : H2Pi) -
      p.d • h10DerivL (h2DirichletToH10L u2) -
      p.alpha3 • h1ValL (h2LowerL (phi2 : H2Pi)) -
      p.alpha2 • h1ValL (h2LowerL (psi2 : H2Pi)), h1ValL (h2LowerL (psi2 : H2Pi))⟫_ℝ = 0 := by
    rw [heq3, inner_zero_left]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    at hip1 hip2 hip3
  rw [ibp_h2Dirichlet_h10, ibp_h1_h10Deriv, ibp_h1_h10Deriv] at hip1
  rw [ibp_h2Star_h1, ibp_h2Star_h1] at hip2 hip3
  have hbilin0 : laxBilin p V V = 0 := by
    rw [laxBilin_apply]
    dsimp only [V]
    rw [laxBilinFun_self_of_coe p (h2StarToH1StarL_coe phi2) (h2StarToH1StarL_coe psi2)]
    linarith only [hip1, hip2, hip3]
  obtain ⟨c_coerc, hc_coerc, hcoerc⟩ := laxBilin_isCoercive p
  have hV_le := hcoerc V
  rw [hbilin0, mul_assoc] at hV_le
  have hsq : ‖V‖ ^ 2 ≤ 0 := by
    have h1 : ‖V‖ * ‖V‖ ≤ 0 := nonpos_of_mul_nonpos_right hV_le hc_coerc
    simpa only [sq] using h1
  have hV0 : V = 0 := norm_le_zero_iff.mp
    (le_of_pow_le_pow_left₀ two_ne_zero le_rfl (by simpa using hsq))
  refine ⟨h2DirichletToH10L_injective (by simpa [V] using congrArg LaxSpace.u hV0),
    h2StarToH1StarL_injective (by simpa [V] using congrArg LaxSpace.phi hV0),
    h2StarToH1StarL_injective (by simpa [V] using congrArg LaxSpace.psi hV0)⟩

private lemma ker_neg_doublePorousOperator (p : DoublePorousParams)
    (U : (doublePorousOperator p).domain) (h : -(doublePorousOperator p U) = 0) :
    U = 0 := by
  obtain ⟨d, rfl⟩ := exists_operatorDomainMk_eq p U
  rw [doublePorousOperator_apply_domainLift] at h
  have hop : operatorFormula p d = 0 := neg_eq_zero.mp h
  rcases d with ⟨u2, v1, phi2, phiVel1, psi2, psiVel1⟩
  have hv1 : v1 = 0 := by
    have h1 := congrArg (fun E : EnergyState p ↦ E.toProd.u) hop
    rw [operatorFormula_u, energyState_zero_u] at h1
    exact h1
  have hphiVel1 : phiVel1 = 0 := by
    have h1 := congrArg (fun E : EnergyState p ↦ E.toProd.phi) hop
    rw [operatorFormula_phi, energyState_zero_phi] at h1
    exact h1
  have hpsiVel1 : psiVel1 = 0 := by
    have h1 := congrArg (fun E : EnergyState p ↦ E.toProd.psi) hop
    rw [operatorFormula_psi, energyState_zero_psi] at h1
    exact h1
  have heq1 : p.mu • h2Deriv2L (u2 : H2Pi) +
      p.b • h1DerivL (h2LowerL (phi2 : H2Pi)) +
      p.d • h1DerivL (h2LowerL (psi2 : H2Pi)) = 0 := by
    have h1 := congrArg (fun E : EnergyState p ↦ E.toProd.v) hop
    rw [operatorFormula_v, energyState_zero_v] at h1
    exact smul_eq_zero_of_inv_smul_eq_zero p.rho_pos.ne' h1
  have heq2 : p.alpha • h2Deriv2L (phi2 : H2Pi) + p.beta • h2Deriv2L (psi2 : H2Pi) -
      p.b • h10DerivL (h2DirichletToH10L u2) -
      p.alpha1 • h1ValL (h2LowerL (phi2 : H2Pi)) -
      p.alpha3 • h1ValL (h2LowerL (psi2 : H2Pi)) = 0 := by
    have h1 := congrArg (fun E : EnergyState p ↦ (E.toProd.phiVel : L2Pi)) hop
    rw [operatorFormula_phiVel, energyState_zero_phiVel] at h1
    rw [hphiVel1, hpsiVel1] at h1
    simp only [Submodule.coe_zero, map_zero, smul_zero, sub_zero] at h1
    exact smul_eq_zero_of_inv_smul_eq_zero p.kappa1_pos.ne' h1
  have heq3 : p.beta • h2Deriv2L (phi2 : H2Pi) + p.gamma • h2Deriv2L (psi2 : H2Pi) -
      p.d • h10DerivL (h2DirichletToH10L u2) -
      p.alpha3 • h1ValL (h2LowerL (phi2 : H2Pi)) -
      p.alpha2 • h1ValL (h2LowerL (psi2 : H2Pi)) = 0 := by
    have h1 := congrArg (fun E : EnergyState p ↦ (E.toProd.psiVel : L2Pi)) hop
    rw [operatorFormula_psiVel, energyState_zero_psiVel] at h1
    rw [hphiVel1, hpsiVel1] at h1
    simp only [Submodule.coe_zero, map_zero, smul_zero, sub_zero] at h1
    exact smul_eq_zero_of_inv_smul_eq_zero p.kappa2_pos.ne' h1
  obtain ⟨hu2_0, hphi2_0, hpsi2_0⟩ := ker_neg_lax_eq_zero p u2 phi2 psi2 heq1 heq2 heq3
  apply Subtype.ext
  rw [operatorDomainMk_coe, hu2_0, hv1, hphi2_0, hphiVel1, hpsi2_0, hpsiVel1]
  exact (domainLift p).map_zero

/-- The operator `- 𝒜` is bijective from `D(𝒜)` onto `ℋ` (`0 ∈ ρ(𝒜)`, line 818). -/
theorem bijective_neg_doublePorousOperator (p : DoublePorousParams) :
    Function.Bijective fun U : (doublePorousOperator p).domain ↦ -(doublePorousOperator p U) := by
  refine ⟨fun U₁ U₂ h ↦ ?_, exists_neg_doublePorousOperator_eq p⟩
  have h1 : doublePorousOperator p U₁ = doublePorousOperator p U₂ := neg_inj.mp h
  have hsub : -(doublePorousOperator p (U₁ - U₂)) = 0 := by
    rw [(doublePorousOperator p).map_sub U₁ U₂, h1, sub_self, neg_zero]
  exact sub_eq_zero.mp (ker_neg_doublePorousOperator p (U₁ - U₂) hsub)

private def zeroResolventFun (p : DoublePorousParams) (F : EnergyState p) : EnergyState p :=
  ((bijective_neg_doublePorousOperator p).surjective F).choose.val

private lemma neg_doublePorousOperator_zeroResolventFun (p : DoublePorousParams)
    (F : EnergyState p) :
    -(doublePorousOperator p ((bijective_neg_doublePorousOperator p).surjective F).choose) = F :=
  ((bijective_neg_doublePorousOperator p).surjective F).choose_spec

private lemma zeroResolventFun_neg_apply (p : DoublePorousParams)
    (U : (doublePorousOperator p).domain) :
    zeroResolventFun p (-(doublePorousOperator p U)) = (U : EnergyState p) := by
  have h := (bijective_neg_doublePorousOperator p).injective
    (neg_doublePorousOperator_zeroResolventFun p (-(doublePorousOperator p U)))
  exact congrArg Subtype.val h

private lemma zeroResolvent_lax_sol (p : DoublePorousParams) (F : EnergyState p)
    (u2 : H2DirichletPi) (v1 : H10Pi) (phi2 : H2StarPi) (phiVel1 : H1StarPi)
    (psi2 : H2StarPi) (psiVel1 : H1StarPi)
    (hU_neg : operatorFormula p (u2, v1, phi2, phiVel1, psi2, psiVel1) = -F)
    (hphiVel1_eq : phiVel1 = (-F).toProd.phi) (hpsiVel1_eq : psiVel1 = (-F).toProd.psi) :
    (⟨h2DirichletToH10L u2, h2StarToH1StarL phi2, h2StarToH1StarL psi2⟩ : LaxSpace) =
      (laxBilin_isCoercive p).solutionOfFunctional (laxRHS p (-F)) := by
  apply (laxBilin_isCoercive p).eq_solutionOfFunctional
  intro W
  have hv := congrArg (fun E : EnergyState p ↦ p.rho • E.toProd.v) hU_neg
  have hfp := congrArg (fun E : EnergyState p ↦ p.kappa1 • (E.toProd.phiVel : L2Pi)) hU_neg
  have hfs := congrArg (fun E : EnergyState p ↦ p.kappa2 • (E.toProd.psiVel : L2Pi)) hU_neg
  rw [operatorFormula_v, smul_smul, mul_one_div_cancel p.rho_pos.ne', one_smul] at hv
  rw [operatorFormula_phiVel, smul_smul, mul_one_div_cancel p.kappa1_pos.ne', one_smul,
    hphiVel1_eq, hpsiVel1_eq] at hfp
  rw [operatorFormula_psiVel, smul_smul, mul_one_div_cancel p.kappa2_pos.ne', one_smul,
    hphiVel1_eq, hpsiVel1_eq] at hfs
  dsimp only at hv hfp hfs
  have ip1 := congrArg (fun g : L2Pi ↦ ⟪g, h10ValL W.u⟫_ℝ) hv
  have ip2 := congrArg (fun g : L2Pi ↦ ⟪g, h1ValL (W.phi : H1Pi)⟫_ℝ) hfp
  have ip3 := congrArg (fun g : L2Pi ↦ ⟪g, h1ValL (W.psi : H1Pi)⟫_ℝ) hfs
  simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at ip1 ip2 ip3
  have h1a := mul_ibp_h2Dirichlet p.mu u2 W.u
  have h1b := mul_ibp_h1_h10Deriv p.b (h2LowerL (phi2 : H2Pi)) W.u
  have h1c := mul_ibp_h1_h10Deriv p.d (h2LowerL (psi2 : H2Pi)) W.u
  have h2a := mul_ibp_h2Star p.alpha phi2 (W.phi : H1Pi)
  have h2b := mul_ibp_h2Star p.beta psi2 (W.phi : H1Pi)
  have h3a := mul_ibp_h2Star p.beta phi2 (W.psi : H1Pi)
  have h3b := mul_ibp_h2Star p.gamma psi2 (W.psi : H1Pi)
  rw [laxBilin_apply, laxRHS_apply,
    laxBilinFun_of_coe p (h2StarToH1StarL_coe phi2) (h2StarToH1StarL_coe psi2) W,
    laxRHSFun_eq]
  linarith only [ip1, ip2, ip3, h1a, h1b, h1c, h2a, h2b, h3a, h3b]

private lemma prod_norm_le_of_le {A B : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] {a : A} {b : B} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖(a, b)‖ ≤ M := by
  rw [Prod.norm_def]
  exact max_le ha hb

private lemma zeroResolvent_prod_norm_le (p : DoublePorousParams)
    (d : OperatorDomainData) {a b c : ℝ} (hc : 0 ≤ c)
    (h1 : ‖h2DirichletToH10L d.1‖ ≤ a * c) (h2 : ‖h10ValL d.2.1‖ ≤ b * c)
    (h3 : ‖h2StarToH1StarL d.2.2.1‖ ≤ a * c) (h4 : ‖(h1StarValL d.2.2.2.1 : L2Pi)‖ ≤ b * c)
    (h5 : ‖h2StarToH1StarL d.2.2.2.2.1‖ ≤ a * c)
    (h6 : ‖(h1StarValL d.2.2.2.2.2 : L2Pi)‖ ≤ b * c) :
    ‖(domainLift p d).toProd‖ ≤ max a b * c := by
  rw [domainLift_toProd]
  exact prod_norm_le_of_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc))
    (prod_norm_le_of_le (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hc))
      (prod_norm_le_of_le (h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc))
        (prod_norm_le_of_le (h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hc))
          (prod_norm_le_of_le (h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc))
            (h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hc))))))

private lemma zeroResolvent_domain_norm_le (p : DoublePorousParams)
    (Lrhs : EnergyState p →L[ℝ] StrongDual ℝ LaxSpace)
    (C₁ C₂ M_lax C_tot : ℝ) (hC₂ : 0 < C₂)
    (hM_eq : M_lax = ‖(laxBilin_isCoercive p).solutionOfFunctional‖ * ‖Lrhs‖)
    (hC_eq : C_tot = C₂ * (max M_lax C₁ + 1))
    (heq : ∀ E : EnergyState p, ‖E.toProd‖ ≤ C₁ * ‖E‖ ∧ ‖E‖ ≤ C₂ * ‖E.toProd‖)
    (hLrhs : ∀ E, Lrhs E = laxRHS p E)
    (F : EnergyState p) (U : (doublePorousOperator p).domain)
    (hU_eq : -(doublePorousOperator p U) = F) :
    ‖(U : EnergyState p)‖ ≤ C_tot * ‖F‖ := by
  obtain ⟨d, hd_eq⟩ := exists_operatorDomainMk_eq p U
  rw [hd_eq] at hU_eq ⊢
  rw [doublePorousOperator_apply_domainLift] at hU_eq
  rw [operatorDomainMk_coe]
  have hU_neg : operatorFormula p d = -F := neg_eq_iff_eq_neg.mp hU_eq
  rcases d with ⟨u2, v1, phi2, phiVel1, psi2, psiVel1⟩
  have hv1_eq : v1 = (-F).toProd.u := by
    have h1 := congrArg (fun E : EnergyState p ↦ E.toProd.u) hU_neg
    rw [operatorFormula_u] at h1
    exact h1
  have hphiVel1_eq : phiVel1 = (-F).toProd.phi := by
    have h1 := congrArg (fun E : EnergyState p ↦ E.toProd.phi) hU_neg
    rw [operatorFormula_phi] at h1
    exact h1
  have hpsiVel1_eq : psiVel1 = (-F).toProd.psi := by
    have h1 := congrArg (fun E : EnergyState p ↦ E.toProd.psi) hU_neg
    rw [operatorFormula_psi] at h1
    exact h1
  let V : LaxSpace := ⟨h2DirichletToH10L u2, h2StarToH1StarL phi2, h2StarToH1StarL psi2⟩
  have hV_sol : V = (laxBilin_isCoercive p).solutionOfFunctional (laxRHS p (-F)) :=
    zeroResolvent_lax_sol p F u2 v1 phi2 phiVel1 psi2 psiVel1 hU_neg hphiVel1_eq hpsiVel1_eq
  have hV_norm : ‖V‖ ≤ M_lax * ‖F‖ := by
    rw [hV_sol, ← hLrhs (-F)]
    calc ‖(laxBilin_isCoercive p).solutionOfFunctional (Lrhs (-F))‖
        ≤ ‖(laxBilin_isCoercive p).solutionOfFunctional‖ * ‖Lrhs (-F)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(laxBilin_isCoercive p).solutionOfFunctional‖ * (‖Lrhs‖ * ‖-F‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = M_lax * ‖F‖ := by rw [norm_neg, hM_eq]; ring
  have hu_norm : ‖h2DirichletToH10L u2‖ ≤ M_lax * ‖F‖ :=
    (LaxSpace.norm_u_le V).trans hV_norm
  have hphi_norm : ‖h2StarToH1StarL phi2‖ ≤ M_lax * ‖F‖ :=
    (LaxSpace.norm_phi_le V).trans hV_norm
  have hpsi_norm : ‖h2StarToH1StarL psi2‖ ≤ M_lax * ‖F‖ :=
    (LaxSpace.norm_psi_le V).trans hV_norm
  have hv1_norm : ‖h10ValL v1‖ ≤ C₁ * ‖F‖ := by
    rw [hv1_eq, EnergyProd.u_def, EnergyState.toProd_neg]
    change ‖h10ValL (-F.toProd.1)‖ ≤ C₁ * ‖F‖
    rw [map_neg, norm_neg, h10ValL_apply, h1ValL_apply]
    exact ((TauCeti.W1p.norm_value_le (F.toProd.1 : H1Pi)).trans
      (le_max_left _ _)).trans (heq F).1
  have hphiVel1_norm : ‖(h1StarValL phiVel1 : L2Pi)‖ ≤ C₁ * ‖F‖ := by
    rw [hphiVel1_eq, EnergyProd.phi_def, EnergyState.toProd_neg]
    change ‖(h1StarValL (-F.toProd.2.2.1) : L2Pi)‖ ≤ C₁ * ‖F‖
    rw [map_neg, Submodule.coe_neg, norm_neg, h1StarValL_coe, h1ValL_apply]
    exact ((TauCeti.W1p.norm_value_le (F.toProd.2.2.1 : H1Pi)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans
      (heq F).1
  have hpsiVel1_norm : ‖(h1StarValL psiVel1 : L2Pi)‖ ≤ C₁ * ‖F‖ := by
    rw [hpsiVel1_eq, EnergyProd.psi_def, EnergyState.toProd_neg]
    change ‖(h1StarValL (-F.toProd.2.2.2.2.1) : L2Pi)‖ ≤ C₁ * ‖F‖
    rw [map_neg, Submodule.coe_neg, norm_neg, h1StarValL_coe, h1ValL_apply]
    exact ((TauCeti.W1p.norm_value_le (F.toProd.2.2.2.2.1 : H1Pi)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans
      (heq F).1
  have hprod_le : ‖(domainLift p (u2, v1, phi2, phiVel1, psi2, psiVel1)).toProd‖ ≤
      max M_lax C₁ * ‖F‖ :=
    zeroResolvent_prod_norm_le p (u2, v1, phi2, phiVel1, psi2, psiVel1)
      (norm_nonneg F) hu_norm hv1_norm hphi_norm hphiVel1_norm hpsi_norm hpsiVel1_norm
  have hle_max : max M_lax C₁ ≤ max M_lax C₁ + 1 := le_add_of_nonneg_right zero_le_one
  calc ‖domainLift p (u2, v1, phi2, phiVel1, psi2, psiVel1)‖
      ≤ C₂ * ‖(domainLift p (u2, v1, phi2, phiVel1, psi2, psiVel1)).toProd‖ := (heq _).2
    _ ≤ C₂ * (max M_lax C₁ * ‖F‖) := mul_le_mul_of_nonneg_left hprod_le hC₂.le
    _ ≤ C₂ * ((max M_lax C₁ + 1) * ‖F‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_max (norm_nonneg _)) hC₂.le
    _ = C_tot * ‖F‖ := by rw [hC_eq]; ring

private lemma exists_zeroResolventCLM (p : DoublePorousParams) :
    ∃ R₀ : EnergyState p →L[ℝ] EnergyState p,
      LinearPMap.IsResolventAt (doublePorousOperator p) (0 : ℝ) R₀ := by
  obtain ⟨Lrhs, hLrhs⟩ := laxRHS_linear p
  obtain ⟨C₁, C₂, _, hC₂, heq⟩ := EnergyState.exists_norm_equiv p
  set M_lax : ℝ := ‖(laxBilin_isCoercive p).solutionOfFunctional‖ * ‖Lrhs‖
  set C_tot : ℝ := C₂ * (max M_lax C₁ + 1)
  let R₀ : EnergyState p →L[ℝ] EnergyState p :=
    LinearMap.mkContinuous
      { toFun := zeroResolventFun p
        map_add' := fun F₁ F₂ ↦ by
          have hinj := (bijective_neg_doublePorousOperator p).injective
          have h1 := neg_doublePorousOperator_zeroResolventFun p (F₁ + F₂)
          have h2 : -(doublePorousOperator p
              (((bijective_neg_doublePorousOperator p).surjective F₁).choose +
               ((bijective_neg_doublePorousOperator p).surjective F₂).choose)) = F₁ + F₂ := by
            rw [(doublePorousOperator p).map_add, neg_add,
              neg_doublePorousOperator_zeroResolventFun,
              neg_doublePorousOperator_zeroResolventFun]
          exact congrArg Subtype.val (hinj (h1.trans h2.symm))
        map_smul' := fun r F ↦ by
          have hinj := (bijective_neg_doublePorousOperator p).injective
          have h1 := neg_doublePorousOperator_zeroResolventFun p (r • F)
          have h2 : -(doublePorousOperator p
              (r • ((bijective_neg_doublePorousOperator p).surjective F).choose)) = r • F := by
            rw [(doublePorousOperator p).map_smul, ← smul_neg,
              neg_doublePorousOperator_zeroResolventFun]
          exact congrArg Subtype.val (hinj (h1.trans h2.symm)) }
      C_tot
      (fun F ↦ by
        change ‖(((bijective_neg_doublePorousOperator p).surjective F).choose : EnergyState p)‖ ≤
          C_tot * ‖F‖
        exact zeroResolvent_domain_norm_le p Lrhs C₁ C₂ M_lax C_tot hC₂ rfl rfl
          heq hLrhs F _ (neg_doublePorousOperator_zeroResolventFun p F))
  refine ⟨R₀, (LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub).mpr ⟨?_, ?_⟩⟩
  · intro F
    obtain ⟨U, hU⟩ := exists_neg_doublePorousOperator_eq p F
    refine ⟨U, ?_⟩
    simpa only [zero_smul, zero_sub] using hU
  · intro U
    have h1 : (0 : ℝ) • (U : EnergyState p) - doublePorousOperator p U =
        -(doublePorousOperator p U) := by simp
    rw [h1]
    exact zeroResolventFun_neg_apply p U

/-- `0 ∈ ρ(𝒜)` (Section 2, line 818). -/
theorem zero_mem_resolventSet_doublePorousOperator (p : DoublePorousParams) :
    (0 : ℝ) ∈ LinearPMap.resolventSet (doublePorousOperator p) :=
  LinearPMap.mem_resolventSet_iff.mpr (exists_zeroResolventCLM p)

end Papers.arxiv_2307_12690

end
