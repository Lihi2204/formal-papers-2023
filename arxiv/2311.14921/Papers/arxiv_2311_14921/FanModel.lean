module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng Xiong, Haiping Hu, "Graph
   Morphology of Non-Hermitian Bands", arXiv:2311.14921 (v1), https://arxiv.org/abs/2311.14921.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14921.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fan Model: `ℤ₃`-Symmetry, Spectral Graph, Cardano Roots, and Linear DOS

Formalization of the three-fold symmetric fan model (`H(β) = β² + β⁻¹`, `p = 1`, `q = 2`) from
Yuncheng Xiong and Haiping Hu, *Graph Morphology of Non-Hermitian Bands* (`arXiv:2311.14921v1`),
main text and Supplemental Material Sec. (II)(B):

- Bloch Hamiltonian, shifted characteristic polynomial, and `ℤ₃`-symmetry (`fanHam`, `fanPoly`,
  `chpLaurent_fanHam`, `fanPoly_z3_symm`).
- Real Cardano parameters `C_±` on `[0, 3 / 4^{1/3}]`, exact Cardano roots along every branch
  (`fan_cardano_roots_on_branch`), and a counterexample to the SM line-238 multiplication typo
  (`fan_cardano_line238_counterexample`).
- Exact three-branch OBC spectral graph (`fan_spectralGraph`) and triple-root junction at `E = 0`
  (`fan_junction_zero`).
- Exact linear DOS on every open branch (`fan_linearDOS`, SM `\label{eqSM:dosA_z3}`) and endpoint
  divergence (`fan_linearDOS_tendsto_top`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_14921

open Polynomial Complex Matrix Filter Topology
open scoped Real

/-! ### Private Algebraic and Analytic Helpers -/

private lemma fan_sortedRootNorms_eq_of_perm {P : ℂ[X]} {l : List ℝ}
    (hperm : (l : Multiset ℝ) = P.roots.map (fun z : ℂ => ‖z‖))
    (hsort : l.Pairwise (· ≤ ·)) :
    sortedRootNorms P = l := by
  have hp : (sortedRootNorms P).Perm l := by
    rw [← Multiset.coe_eq_coe, sortedRootNorms_coe, hperm]
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sortedRootNorms_pairwise P) hsort

private lemma fan_sortedRootNorms_triple {P : ℂ[X]} {z₁ z₂ z₃ : ℂ}
    (hroots : P.roots = {z₁, z₂, z₃}) (h12 : ‖z₁‖ ≤ ‖z₂‖) (h23 : ‖z₂‖ ≤ ‖z₃‖) :
    sortedRootNorms P = [‖z₁‖, ‖z₂‖, ‖z₃‖] := by
  apply fan_sortedRootNorms_eq_of_perm
  · rw [hroots]; rfl
  · simp [h12, h23, h12.trans h23]

private lemma multiset_triple_swap12 {α : Type*} (a b c : α) :
    ({a, b, c} : Multiset α) = {b, a, c} := by
  simp only [Multiset.insert_eq_cons]
  rw [Multiset.cons_swap a b]

private lemma multiset_triple_swap23 {α : Type*} (a b c : α) :
    ({a, b, c} : Multiset α) = {a, c, b} := by
  simp only [Multiset.insert_eq_cons]
  exact congrArg (a ::ₘ ·) (Multiset.pair_comm b c)

private lemma fan_roots_eq_of_eq_prod_three {P : ℂ[X]} {z₁ z₂ z₃ : ℂ}
    (hP : P = (X - C z₁) * (X - C z₂) * (X - C z₃)) :
    P.roots = {z₁, z₂, z₃} := by
  have h1 : X - C z₁ ≠ 0 := X_sub_C_ne_zero z₁
  have h2 : X - C z₂ ≠ 0 := X_sub_C_ne_zero z₂
  have h3 : X - C z₃ ≠ 0 := X_sub_C_ne_zero z₃
  rw [hP, roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3), roots_mul (mul_ne_zero h1 h2),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

private lemma fan_roots_eq_triple_of_distinct {P : ℂ[X]} {z₁ z₂ z₃ : ℂ}
    (hdeg : P.natDegree = 3) (hP0 : P ≠ 0)
    (hr1 : P.IsRoot z₁) (hr2 : P.IsRoot z₂) (hr3 : P.IsRoot z₃)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    P.roots = {z₁, z₂, z₃} := by
  have hsub : ({z₁, z₂, z₃} : Multiset ℂ) ≤ P.roots := by
    have hnd : ({z₁, z₂, z₃} : Multiset ℂ).Nodup := by simp [h12, h13, h23]
    rw [Multiset.le_iff_subset hnd]
    intro z hz
    rw [Polynomial.mem_roots hP0]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({z₁, z₂, z₃} : Multiset ℂ).card = P.roots.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree (p := P), hdeg]; simp
  exact (Multiset.eq_of_le_of_card_le hsub hcard.ge).symm

private lemma fan_hasDerivAt_log_norm_comp {g : ℂ → ℂ} {g' z₀ v : ℂ}
    (hg : HasDerivAt g g' z₀) (hg0 : g z₀ ≠ 0) :
    HasDerivAt (fun ε : ℝ => Real.log ‖g (z₀ + (ε : ℂ) * v)‖) ((g' * v / g z₀).re) 0 := by
  have hφ : HasDerivAt (fun ε : ℝ => z₀ + (ε : ℂ) * v) v (0 : ℝ) := by
    have h1 : HasDerivAt (fun ε : ℝ => (ε : ℂ)) (1 : ℂ) (0 : ℝ) :=
      Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const v).const_add z₀
  have hcomp : HasDerivAt (fun ε : ℝ => g (z₀ + (ε : ℂ) * v)) (g' * v) (0 : ℝ) := by
    have hg' : HasFDerivAt g
        ((ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ)
        (z₀ + ((0 : ℝ) : ℂ) * v) := by
      simpa using hg.hasFDerivAt.restrictScalars ℝ
    have h1 := (hg'.comp (0 : ℝ) hφ.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, mul_comm] using h1
  set f : ℝ → ℂ := fun ε => g (z₀ + (ε : ℂ) * v)
  have hf0 : f 0 ≠ 0 := by simpa [f] using hg0
  have hre : HasDerivAt (fun ε : ℝ => (f ε).re) (g' * v).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have him : HasDerivAt (fun ε : ℝ => (f ε).im) (g' * v).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hnsq : HasDerivAt (fun ε : ℝ => (f ε).re ^ 2 + (f ε).im ^ 2)
      (2 * (f 0).re * (g' * v).re + 2 * (f 0).im * (g' * v).im) 0 := by
    convert (hre.pow 2).add (him.pow 2) using 1
    ring
  have hpos : 0 < (f 0).re ^ 2 + (f 0).im ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply]
    exact Complex.normSq_pos.mpr hf0
  have hlog := (hnsq.log hpos.ne').const_mul (1 / 2 : ℝ)
  have heq : (fun ε : ℝ => Real.log ‖f ε‖) =
      fun ε : ℝ => (1 / 2 : ℝ) * Real.log ((f ε).re ^ 2 + (f ε).im ^ 2) := by
    ext ε
    rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply, sq, sq]
    ring
  rw [heq]
  convert hlog using 1
  have hf0eq : f 0 = g z₀ := by simp [f]
  rw [hf0eq, Complex.div_re, Complex.normSq_apply]
  have hne : (g z₀).re * (g z₀).re + (g z₀).im * (g z₀).im ≠ 0 := by
    rw [← sq, ← sq, ← hf0eq]; exact hpos.ne'
  field_simp [hne]

private lemma fan_hasOneSidedDeriv_of_eventually_eq {Φ : ℂ → ℝ} {f : ℝ → ℝ} {E v : ℂ} {d : ℝ}
    (hf : HasDerivAt f d 0) (h0 : Φ E = f 0)
    (hEv : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), Φ (E + (ε : ℂ) * v) = f ε) :
    HasOneSidedDeriv Φ E v d := by
  rw [hasOneSidedDeriv_iff]
  have ht : Tendsto (fun ε : ℝ => (f ε - f 0) / ε)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds d) := by
    simpa [zero_add, smul_eq_mul, div_eq_inv_mul] using hf.tendsto_slope_zero_right
  refine ht.congr' ?_
  filter_upwards [hEv] with ε hε
  rw [hε, h0]

private lemma fan_localInverse_apply {h : ℂ → ℂ} {h' z₀ : ℂ}
    (hh : HasStrictDerivAt h h' z₀) (hh' : h' ≠ 0) :
    hh.localInverse h h' z₀ hh' (h z₀) = z₀ :=
  HasStrictFDerivAt.localInverse_apply_image (hf := hh.hasStrictFDerivAt_equiv hh')

/-! ### Hamiltonian, `ℤ₃` Root of Unity, and Cardano Parameters -/

/-- The `1 × 1` Bloch Hamiltonian `H(β) = β² + β⁻¹` of the three-fold symmetric fan model. -/
noncomputable def fanHam : Matrix (Fin 1) (Fin 1) (LaurentPolynomial ℂ) :=
  Matrix.of fun _ _ => LaurentPolynomial.T 2 + LaurentPolynomial.T (-1)

lemma fanHam_def :
    fanHam = Matrix.of fun _ _ => LaurentPolynomial.T 2 + LaurentPolynomial.T (-1) := by
  rfl

/-- The shifted characteristic polynomial `P_E(β) = β f(E, β) = β³ - E β + 1`
of the fan model (`p = 1`, `q = 2`). -/
noncomputable def fanPoly (E : ℂ) : ℂ[X] :=
  X ^ 3 - C E * X + 1

lemma fanPoly_def (E : ℂ) : fanPoly E = X ^ 3 - C E * X + 1 := by
  rfl

/-- `fanPoly E` is the `β`-shift of `chpLaurent fanHam E`. -/
theorem chpLaurent_fanHam (E : ℂ) :
    chpLaurent fanHam E * LaurentPolynomial.T 1 = Polynomial.toLaurent (fanPoly E) := by
  rw [chpLaurent_def, fanHam_def, fanPoly_def, Matrix.det_fin_one]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, map_add, map_sub, map_mul, map_pow, map_one,
    Polynomial.toLaurent_C, Polynomial.toLaurent_X]
  have hT3 : (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial ℂ) * LaurentPolynomial.T 1 =
      LaurentPolynomial.T 1 ^ 3 := by
    rw [pow_three, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    norm_num
  have hTm : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℂ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  rw [sub_mul, add_mul, hT3, hTm]
  ring

/-- The primitive cube root of unity `ω = exp(2πi / 3)` generating the `ℤ₃` symmetry of the
fan model. -/
noncomputable def fanOmega : ℂ := Complex.exp (2 * Real.pi * I / 3)

lemma fanOmega_def : fanOmega = Complex.exp (2 * Real.pi * I / 3) := by
  rfl

/-- Explicit real/imaginary decomposition `ω = -1/2 + i √3 / 2`. -/
lemma fanOmega_eq : fanOmega = -(1 / 2 : ℂ) + I * (Real.sqrt 3 / 2 : ℝ) := by
  rw [fanOmega_def]
  have harg : 2 * (Real.pi : ℂ) * I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring

@[simp]
lemma fanOmega_cube : fanOmega ^ 3 = 1 := by
  rw [fanOmega_def, ← Complex.exp_nat_mul]
  have : (3 : ℕ) * (2 * (Real.pi : ℂ) * I / 3) = 2 * Real.pi * I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

@[simp]
lemma norm_fanOmega : ‖fanOmega‖ = 1 := by
  rw [fanOmega_def]
  have harg : 2 * (Real.pi : ℂ) * I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma fanOmega_sq_add_add_one : fanOmega ^ 2 + fanOmega + 1 = 0 := by
  rw [fanOmega_eq]
  have hsq : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2 = (3 / 4 : ℂ) := by
    have h : (Real.sqrt 3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Complex.ofReal_pow, h]; push_cast; ring
  have h1 : (-(1 / 2 : ℂ) + I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) ^ 2 +
      (-(1 / 2 : ℂ) + I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) + 1 =
      (3 / 4 : ℂ) + I ^ 2 * ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2 := by ring
  rw [h1, I_sq, hsq]; ring

lemma fanOmega_conj : starRingEnd ℂ fanOmega = fanOmega ^ 2 := by
  have h1 : fanOmega ^ 2 = -(1 : ℂ) - fanOmega := by
    linear_combination fanOmega_sq_add_add_one
  rw [h1, fanOmega_eq]
  simp [map_ofNat]; ring

private lemma fanOmega_sq_eq : fanOmega ^ 2 = -(1 / 2 : ℂ) - I * (Real.sqrt 3 / 2 : ℝ) := by
  rw [← fanOmega_conj, fanOmega_eq]
  simp [map_ofNat]; ring

/-- The endpoint radius `3 / 4^{1/3}` of each of the three branches of the fan spectral graph. -/
noncomputable def fanBranchRadius : ℝ := 3 / (4 : ℝ) ^ ((1 : ℝ) / 3)

lemma fanBranchRadius_def : fanBranchRadius = 3 / (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  rfl

lemma fanBranchRadius_pos : 0 < fanBranchRadius := by
  rw [fanBranchRadius_def]; positivity

lemma fanBranchRadius_cube : fanBranchRadius ^ 3 = 27 / 4 := by
  rw [fanBranchRadius_def, div_pow]
  have h4 : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
    have := Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ 4 by norm_num) (show 3 ≠ 0 by norm_num)
    simpa [one_div] using this
  rw [h4]; norm_num

private lemma fanBranchRadius_eq_three_u_sq :
    fanBranchRadius = 3 * ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
  set u : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hu_cube : u ^ 3 = 1 / 2 := by
    have := Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show 3 ≠ 0 by norm_num)
    simpa [u, one_div] using this
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) = u⁻¹ ^ 2 := by
    have h4c : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
      have := Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ 4 by norm_num) (show 3 ≠ 0 by norm_num)
      simpa [one_div] using this
    have h1 : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (u⁻¹ ^ 2) ^ 3 := by
      rw [h4c, ← pow_mul, mul_comm 2 3, pow_mul, inv_pow, hu_cube]; norm_num
    exact (pow_left_inj₀ (by positivity) (by positivity) (show 3 ≠ 0 by norm_num)).mp h1
  rw [fanBranchRadius_def, h4, inv_pow, div_inv_eq_mul]

/-- Real cube-root parameter `C_+(r) = -((1/2 - √(1/4 - r³/27))^{1/3})` on `[0, 3 / 4^{1/3}]`. -/
noncomputable def fanCPlus (r : ℝ) : ℝ :=
  -((1 / 2 - Real.sqrt (1 / 4 - r ^ 3 / 27)) ^ ((1 : ℝ) / 3))

lemma fanCPlus_def (r : ℝ) :
    fanCPlus r = -((1 / 2 - Real.sqrt (1 / 4 - r ^ 3 / 27)) ^ ((1 : ℝ) / 3)) := by
  rfl

/-- Real cube-root parameter `C_-(r) = -((1/2 + √(1/4 - r³/27))^{1/3})` on `[0, 3 / 4^{1/3}]`. -/
noncomputable def fanCMinus (r : ℝ) : ℝ :=
  -((1 / 2 + Real.sqrt (1 / 4 - r ^ 3 / 27)) ^ ((1 : ℝ) / 3))

lemma fanCMinus_def (r : ℝ) :
    fanCMinus r = -((1 / 2 + Real.sqrt (1 / 4 - r ^ 3 / 27)) ^ ((1 : ℝ) / 3)) := by
  rfl

private lemma fanDisc_nonneg {r : ℝ} (hr : r ∈ Set.Icc 0 fanBranchRadius) :
    0 ≤ 1 / 4 - r ^ 3 / 27 := by
  have h1 : r ^ 3 ≤ fanBranchRadius ^ 3 := pow_le_pow_left₀ hr.1 hr.2 3
  rw [fanBranchRadius_cube] at h1
  linarith

private lemma sqrt_fanDisc_le_half {r : ℝ} (hr : r ∈ Set.Icc 0 fanBranchRadius) :
    Real.sqrt (1 / 4 - r ^ 3 / 27) ≤ 1 / 2 := by
  have h1 : 1 / 4 - r ^ 3 / 27 ≤ 1 / 4 := by linarith [pow_nonneg hr.1 3]
  calc Real.sqrt (1 / 4 - r ^ 3 / 27) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt h1
    _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma fanCPlus_cube {r : ℝ} (hr : r ∈ Set.Icc 0 fanBranchRadius) :
    fanCPlus r ^ 3 = -(1 / 2) + Real.sqrt (1 / 4 - r ^ 3 / 27) := by
  rw [fanCPlus_def, neg_pow]
  have hcube : ((1 / 2 - Real.sqrt (1 / 4 - r ^ 3 / 27)) ^ ((1 : ℝ) / 3)) ^ 3 =
      1 / 2 - Real.sqrt (1 / 4 - r ^ 3 / 27) := by
    have := Real.rpow_inv_natCast_pow
      (by linarith [sqrt_fanDisc_le_half hr] : 0 ≤ 1 / 2 - Real.sqrt (1 / 4 - r ^ 3 / 27))
      (show 3 ≠ 0 by norm_num)
    simpa [one_div] using this
  rw [hcube]; ring

lemma fanCMinus_cube (r : ℝ) :
    fanCMinus r ^ 3 = -(1 / 2) - Real.sqrt (1 / 4 - r ^ 3 / 27) := by
  rw [fanCMinus_def, neg_pow]
  have hcube : ((1 / 2 + Real.sqrt (1 / 4 - r ^ 3 / 27)) ^ ((1 : ℝ) / 3)) ^ 3 =
      1 / 2 + Real.sqrt (1 / 4 - r ^ 3 / 27) := by
    have := Real.rpow_inv_natCast_pow
      (by linarith [Real.sqrt_nonneg (1 / 4 - r ^ 3 / 27)] :
        0 ≤ 1 / 2 + Real.sqrt (1 / 4 - r ^ 3 / 27))
      (show 3 ≠ 0 by norm_num)
    simpa [one_div] using this
  rw [hcube]; ring

lemma fanCPlus_mul_fanCMinus {r : ℝ} (hr : r ∈ Set.Icc 0 fanBranchRadius) :
    fanCPlus r * fanCMinus r = r / 3 := by
  have hprod_cube : (fanCPlus r * fanCMinus r) ^ 3 = (r / 3) ^ 3 := by
    rw [mul_pow, fanCPlus_cube hr, fanCMinus_cube r]
    have hsq : Real.sqrt (1 / 4 - r ^ 3 / 27) ^ 2 = 1 / 4 - r ^ 3 / 27 :=
      Real.sq_sqrt (fanDisc_nonneg hr)
    linear_combination -hsq
  have hnn : 0 ≤ fanCPlus r * fanCMinus r := by
    rw [fanCPlus_def, fanCMinus_def, neg_mul_neg]
    exact mul_nonneg (Real.rpow_nonneg (by linarith [sqrt_fanDisc_le_half hr]) _)
      (Real.rpow_nonneg (by linarith [Real.sqrt_nonneg (1 / 4 - r ^ 3 / 27)]) _)
  exact (pow_left_inj₀ hnn (by linarith [hr.1]) (show 3 ≠ 0 by norm_num)).mp hprod_cube

/-! ### `ℤ₃`-Symmetry, Cardano Roots, and Erratum Counterexample -/

private lemma fanPoly_natDegree (E : ℂ) : (fanPoly E).natDegree = 3 := by
  rw [fanPoly_def]
  have h1 : (X ^ 3 - C E * X : ℂ[X]).natDegree = 3 := by
    have hd : (C E * X).natDegree < (X ^ 3 : ℂ[X]).natDegree := by
      have hle : (C E * X).natDegree ≤ 1 :=
        natDegree_mul_le.trans (by simp [natDegree_C, natDegree_X])
      rw [natDegree_X_pow]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hd, natDegree_X_pow]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, h1]; omega), h1]

private lemma fanPoly_leadingCoeff (E : ℂ) : (fanPoly E).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, fanPoly_natDegree, fanPoly_def]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

private lemma fanPoly_ne_zero (E : ℂ) : fanPoly E ≠ 0 := by
  intro h0; have := fanPoly_natDegree E; rw [h0, natDegree_zero] at this; omega

private lemma fanPoly_roots_z3 (E : ℂ) :
    (fanPoly (fanOmega * E)).roots = (fanPoly E).roots.map (fun z => fanOmega ^ 2 * z) := by
  have hsplit : fanPoly E = ((fanPoly E).roots.map fun a => X - C a).prod :=
    Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits _)
      (Polynomial.Monic.def.mpr (fanPoly_leadingCoeff E))
  have hsub : fanPoly (fanOmega * E) = (fanPoly E).comp (C fanOmega * X) := by
    rw [fanPoly_def, fanPoly_def]
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp]
    rw [mul_pow, ← C_pow, fanOmega_cube, map_one, one_mul, map_mul]
    ring
  have hcard : (fanPoly E).roots.card = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, fanPoly_natDegree]
  have hfac : fanPoly (fanOmega * E) =
      (((fanPoly E).roots.map fun z => fanOmega ^ 2 * z).map fun a => X - C a).prod := by
    conv_lhs => rw [hsub, hsplit, Polynomial.multiset_prod_comp, Multiset.map_map]
    have hitem : ∀ a : ℂ, ((fun p => p.comp (C fanOmega * X)) ∘ fun a => X - C a) a =
        C fanOmega * (X - C (fanOmega ^ 2 * a)) := by
      intro a
      have hw3 : fanOmega * fanOmega ^ 2 = 1 := by
        rw [show fanOmega * fanOmega ^ 2 = fanOmega ^ 3 by ring, fanOmega_cube]
      simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
        mul_sub, ← map_mul, ← mul_assoc, hw3, one_mul]
    have hmap : ((fanPoly E).roots.map ((fun p => p.comp (C fanOmega * X)) ∘ fun a => X - C a)) =
        ((fanPoly E).roots.map fun a => C fanOmega * (X - C (fanOmega ^ 2 * a))) :=
      Multiset.map_congr rfl fun a _ => hitem a
    rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      hcard, ← C_pow, fanOmega_cube, map_one, one_mul, Multiset.map_map]
    rfl
  rw [hfac, Polynomial.roots_multiset_prod_X_sub_C]

private lemma fanPoly_roots_z3_pow (m : ℕ) (E : ℂ) :
    (fanPoly (fanOmega ^ m * E)).roots =
      (fanPoly E).roots.map (fun z => (fanOmega ^ 2) ^ m * z) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, fanPoly_roots_z3, ih, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp [pow_succ', mul_assoc]

private lemma sortedRootNorms_fanPoly_z3 (E : ℂ) :
    sortedRootNorms (fanPoly (fanOmega * E)) = sortedRootNorms (fanPoly E) := by
  apply fan_sortedRootNorms_eq_of_perm
  · rw [fanPoly_roots_z3, Multiset.map_map, sortedRootNorms_coe]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp [norm_pow, norm_fanOmega]
  · exact sortedRootNorms_pairwise (fanPoly E)

private lemma sortedRootNorms_fanPoly_z3_pow (m : ℕ) (E : ℂ) :
    sortedRootNorms (fanPoly (fanOmega ^ m * E)) = sortedRootNorms (fanPoly E) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, sortedRootNorms_fanPoly_z3, ih]

/-- `ℤ₃`-symmetry of the fan model: rotation `E ↦ ω E` leaves both the local potential and
the spectral graph invariant. -/
theorem fanPoly_z3_symm (E : ℂ) :
    localPotential 1 (fanPoly (fanOmega * E)) = localPotential 1 (fanPoly E) ∧
    (fanOmega * E ∈ spectralGraph 1 fanPoly ↔ E ∈ spectralGraph 1 fanPoly) := by
  have hs := sortedRootNorms_fanPoly_z3 E
  refine ⟨?_, ?_⟩
  · rw [localPotential_def, localPotential_def, fanPoly_leadingCoeff, fanPoly_leadingCoeff, hs]
  · simp [mem_spectralGraph_iff, inSpectralGraph_iff, fanPoly_natDegree, nthRootNorm_def, hs]

private lemma fanPoly_factor_branch_zero {ξ : ℝ} (hξ : ξ ∈ Set.Icc 0 fanBranchRadius) :
    let β : Fin 3 → ℂ := fun j =>
      fanOmega ^ (j : ℕ) * (fanCPlus ξ : ℂ) +
      fanOmega ^ (((0 : Fin 3) - j : Fin 3) : ℕ) * (fanCMinus ξ : ℂ)
    fanPoly (ξ : ℂ) = (X - C (β 0)) * (X - C (β 1)) * (X - C (β 2)) := by
  intro β
  set cp : ℂ := (fanCPlus ξ : ℂ)
  set cm : ℂ := (fanCMinus ξ : ℂ)
  have hcpcm : cp * cm = (ξ : ℂ) / 3 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (fanCPlus_mul_fanCMinus hξ)
    simpa [cp, cm] using this
  have hsum_cube : cp ^ 3 + cm ^ 3 = -1 := by
    have h3 : fanCPlus ξ ^ 3 + fanCMinus ξ ^ 3 = -1 := by
      linarith [fanCPlus_cube hξ, fanCMinus_cube ξ]
    have := congrArg (fun r : ℝ => (r : ℂ)) h3
    simpa [cp, cm] using this
  have hw := fanOmega_sq_add_add_one
  have hw2 : fanOmega ^ 2 = -1 - fanOmega := by linear_combination hw
  have h01 : (((0 : Fin 3) - 1 : Fin 3) : ℕ) = 2 := by decide
  have h02 : (((0 : Fin 3) - 2 : Fin 3) : ℕ) = 1 := by decide
  have h0 : β 0 = cp + cm := by simp [β, cp, cm]
  have h1 : β 1 = fanOmega * cp + fanOmega ^ 2 * cm := by
    dsimp only [β]; rw [h01]; simp [cp, cm]
  have h2 : β 2 = fanOmega ^ 2 * cp + fanOmega * cm := by
    dsimp only [β]; rw [h02]; simp [cp, cm]
  have hβ_sum : β 0 + β 1 + β 2 = 0 := by
    rw [h0, h1, h2]; linear_combination (cp + cm) * hw
  have hβ_pair : β 0 * β 1 + β 1 * β 2 + β 2 * β 0 = -(ξ : ℂ) := by
    rw [h0, h1, h2, hw2]
    linear_combination (-(cp ^ 2) - cm ^ 2 + 2 * cp * cm) * hw - 3 * hcpcm
  have hβ_prod : β 0 * β 1 * β 2 = -1 := by
    rw [h0, h1, h2, hw2]
    linear_combination hsum_cube + (cp + cm) * (-(cp ^ 2) - cm ^ 2 + 2 * cp * cm) * hw
  rw [fanPoly_def]
  have hexp : (X - C (β 0)) * (X - C (β 1)) * (X - C (β 2)) =
      X ^ 3 - C (β 0 + β 1 + β 2) * X ^ 2 +
        C (β 0 * β 1 + β 1 * β 2 + β 2 * β 0) * X - C (β 0 * β 1 * β 2) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, hβ_sum, hβ_pair, hβ_prod]
  simp only [map_zero, zero_mul, sub_zero, map_neg, map_one, neg_mul, sub_neg_eq_add]
  ring

private lemma fanOmega_pow_mod3 (k : ℕ) : fanOmega ^ k = fanOmega ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, fanOmega_cube, one_pow, one_mul]

/-- Exact Cardano roots along the `m`-th branch `E = ω^m ξ` (`ξ ∈ [0, 3 / 4^{1/3}]`) of the
fan model spectral graph. -/
theorem fan_cardano_roots_on_branch (m : Fin 3) {ξ : ℝ} (hξ : ξ ∈ Set.Icc 0 fanBranchRadius) :
    let β : Fin 3 → ℂ := fun j =>
      fanOmega ^ (j : ℕ) * (fanCPlus ξ : ℂ) +
      fanOmega ^ ((m - j : Fin 3) : ℕ) * (fanCMinus ξ : ℂ)
    (fanPoly (fanOmega ^ (m : ℕ) * (ξ : ℂ))).roots = {β 0, β 1, β 2} ∧
      ∀ j : Fin 3, (fanPoly (fanOmega ^ (m : ℕ) * (ξ : ℂ))).IsRoot (β j) := by
  intro β
  set β₀ : Fin 3 → ℂ := fun j =>
    fanOmega ^ (j : ℕ) * (fanCPlus ξ : ℂ) +
    fanOmega ^ (((0 : Fin 3) - j : Fin 3) : ℕ) * (fanCMinus ξ : ℂ)
  have hroots0 : (fanPoly (ξ : ℂ)).roots = {β₀ 0, β₀ 1, β₀ 2} :=
    fan_roots_eq_of_eq_prod_three (fanPoly_factor_branch_zero hξ)
  have hshift : ∀ j : Fin 3, (fanOmega ^ 2) ^ (m : ℕ) * β₀ j = β (j - m) := by
    intro j
    have hpow1 : (fanOmega ^ 2) ^ (m : ℕ) * fanOmega ^ (j : ℕ) =
        fanOmega ^ ((j - m : Fin 3) : ℕ) := by
      rw [← pow_mul, ← pow_add, fanOmega_pow_mod3, fanOmega_pow_mod3]
      congr 1; fin_cases m <;> fin_cases j <;> decide
    have hpow2 : (fanOmega ^ 2) ^ (m : ℕ) * fanOmega ^ (((0 : Fin 3) - j : Fin 3) : ℕ) =
        fanOmega ^ ((m - (j - m) : Fin 3) : ℕ) := by
      rw [← pow_mul, ← pow_add, fanOmega_pow_mod3, fanOmega_pow_mod3]
      congr 1; fin_cases m <;> fin_cases j <;> decide
    simp only [β₀, β, mul_add, ← mul_assoc, hpow1, hpow2]
  have hroots : (fanPoly (fanOmega ^ (m : ℕ) * (ξ : ℂ))).roots = {β 0, β 1, β 2} := by
    rw [fanPoly_roots_z3_pow, hroots0]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hshift]
    fin_cases m
    · simp
    · change ({β 2, β 0, β 1} : Multiset ℂ) = {β 0, β 1, β 2}
      rw [multiset_triple_swap12, multiset_triple_swap23]
    · change ({β 1, β 2, β 0} : Multiset ℂ) = {β 0, β 1, β 2}
      rw [multiset_triple_swap23, multiset_triple_swap12]
  refine ⟨hroots, fun j => ?_⟩
  rw [← Polynomial.mem_roots (fanPoly_ne_zero _), hroots]
  fin_cases j <;> simp

/-- Counterexample refuting the Cardano formula `ω^j C_+ + (1/3) E ω^{-j} C_+` (which multiplies
instead of dividing by `C_+`): it fails to produce roots of `fanPoly E` both at `E = 0` (for
every `j`) and at `E = 3 / 4^{1/3}`, `j = 0`. -/
theorem fan_cardano_line238_counterexample :
    (∀ j : Fin 3, ¬ (fanPoly 0).IsRoot
      (fanOmega ^ (j : ℕ) * (fanCPlus 0 : ℂ) +
        (1 / 3 : ℂ) * (0 : ℂ) * fanOmega ^ ((-j : Fin 3) : ℕ) * (fanCPlus 0 : ℂ))) ∧
    ¬ (fanPoly (fanBranchRadius : ℂ)).IsRoot
      (fanOmega ^ (0 : ℕ) * (fanCPlus fanBranchRadius : ℂ) +
        (1 / 3 : ℂ) * (fanBranchRadius : ℂ) * fanOmega ^ (0 : ℕ) *
          (fanCPlus fanBranchRadius : ℂ)) := by
  constructor
  · intro j hroot
    have hcp0 : fanCPlus 0 = 0 := by
      rw [fanCPlus_def]
      have hsq : Real.sqrt (1 / 4 - (0 : ℝ) ^ 3 / 27) = 1 / 2 := by
        rw [show (1 / 4 - (0 : ℝ) ^ 3 / 27 : ℝ) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsq, sub_self, Real.zero_rpow (by norm_num), neg_zero]
    rw [Polynomial.IsRoot, fanPoly_def] at hroot
    simp [hcp0] at hroot
  · intro hroot
    set u : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
    have hu_cube : u ^ 3 = 1 / 2 := by
      have := Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show 3 ≠ 0 by norm_num)
      simpa [u, one_div] using this
    have hu_lt_one : u < 1 := by
      by_contra hge
      have h1 : (1 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 3
      linarith
    have hdisc : 1 / 4 - fanBranchRadius ^ 3 / 27 = 0 := by
      rw [fanBranchRadius_cube]; norm_num
    have hcp : fanCPlus fanBranchRadius = -u := by
      rw [fanCPlus_def, hdisc, Real.sqrt_zero, sub_zero]
    have hbr : fanBranchRadius = 3 * u ^ 2 := fanBranchRadius_eq_three_u_sq
    rw [Polynomial.IsRoot, fanPoly_def, hcp, hbr] at hroot
    simp only [pow_zero, one_mul, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
      eval_one] at hroot
    have hreal : ((-u + (1 / 3 : ℝ) * (3 * u ^ 2) * (-u)) ^ 3 -
        (3 * u ^ 2) * (-u + (1 / 3 : ℝ) * (3 * u ^ 2) * (-u)) + 1 : ℝ) = 0 := by
      have hc : (((-u + (1 / 3 : ℝ) * (3 * u ^ 2) * (-u)) ^ 3 -
          (3 * u ^ 2) * (-u + (1 / 3 : ℝ) * (3 * u ^ 2) * (-u)) + 1 : ℝ) : ℂ) = 0 := by
        simpa [mul_one] using hroot
      exact_mod_cast hc
    have hy : -u + (1 / 3 : ℝ) * (3 * u ^ 2) * (-u) = -(u + 1 / 2) := by
      linear_combination -hu_cube
    rw [hy] at hreal
    have hval : (-(u + 1 / 2)) ^ 3 - (3 * u ^ 2) * (-(u + 1 / 2)) + 1 = 15 / 8 - 3 / 4 * u := by
      linear_combination 2 * hu_cube
    linarith

/-! ### Exact OBC Spectral Graph and Triple-Root Junction at `E = 0` -/

private lemma norm_branch_roots_zero {ξ : ℝ} (hξ : ξ ∈ Set.Icc 0 fanBranchRadius) :
    let β : Fin 3 → ℂ := fun j =>
      fanOmega ^ (j : ℕ) * (fanCPlus ξ : ℂ) +
      fanOmega ^ (((0 : Fin 3) - j : Fin 3) : ℕ) * (fanCMinus ξ : ℂ)
    ‖β 1‖ ^ 2 = fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ ∧
    ‖β 2‖ = ‖β 1‖ ∧
    ‖β 0‖ = -(fanCPlus ξ + fanCMinus ξ) ∧
    ‖β 1‖ ≤ ‖β 0‖ := by
  intro β
  set a : ℝ := -fanCPlus ξ
  set b : ℝ := -fanCMinus ξ
  have ha : 0 ≤ a := by
    simp only [a, fanCPlus_def, neg_neg]
    exact Real.rpow_nonneg (by linarith [sqrt_fanDisc_le_half hξ]) _
  have hb : 0 ≤ b := by
    simp only [b, fanCMinus_def, neg_neg]
    exact Real.rpow_nonneg (by linarith [Real.sqrt_nonneg (1 / 4 - ξ ^ 3 / 27)]) _
  have h01 : (((0 : Fin 3) - 1 : Fin 3) : ℕ) = 2 := by decide
  have h02 : (((0 : Fin 3) - 2 : Fin 3) : ℕ) = 1 := by decide
  have hβ1_re : (β 1).re = (a + b) / 2 := by
    dsimp only [β]; rw [h01]; simp only [Fin.val_one, pow_one]
    rw [fanOmega_sq_eq, fanOmega_eq]; simp [a, b]; ring
  have hβ1_im : (β 1).im = Real.sqrt 3 / 2 * (b - a) := by
    dsimp only [β]; rw [h01]; simp only [Fin.val_one, pow_one]
    rw [fanOmega_sq_eq, fanOmega_eq]; simp [a, b]; ring
  have hβ1_sq : ‖β 1‖ ^ 2 = fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ := by
    rw [Complex.sq_norm, Complex.normSq_apply, hβ1_re, hβ1_im]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [a, b]
    linear_combination (fanCPlus ξ - fanCMinus ξ) ^ 2 / 4 * h3
  have hβ2_conj : β 2 = starRingEnd ℂ (β 1) := by
    dsimp only [β]; rw [h01, h02]
    simp only [Fin.val_one, Fin.val_two, pow_one, map_add, map_mul, map_pow,
      Complex.conj_ofReal, fanOmega_conj]
    have hw4 : (fanOmega ^ 2) ^ 2 = fanOmega := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, fanOmega_cube, one_mul, pow_one]
    rw [hw4]
  have hβ2 : ‖β 2‖ = ‖β 1‖ := by rw [hβ2_conj, Complex.norm_conj]
  have hβ0 : ‖β 0‖ = a + b := by
    have h0 : β 0 = ((-(a + b) : ℝ) : ℂ) := by
      simp [β, a, b]; ring
    rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (add_nonneg ha hb)]
  refine ⟨hβ1_sq, hβ2, by rw [hβ0]; simp only [a, b]; ring, ?_⟩
  have hle_sq : ‖β 1‖ ^ 2 ≤ ‖β 0‖ ^ 2 := by
    rw [hβ1_sq, hβ0]
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    simp only [a, b] at hab ⊢
    nlinarith
  nlinarith [norm_nonneg (β 1), norm_nonneg (β 0)]

/-- Exact OBC spectral graph of the fan model: the three-fold symmetric union of branches
`⋃_{m=0}^2 ω^m [0, 3 / 4^{1/3}]`. -/
theorem fan_spectralGraph :
    spectralGraph 1 fanPoly =
      ⋃ m : Fin 3, (fun ξ : ℝ => fanOmega ^ (m : ℕ) * (ξ : ℂ)) '' Set.Icc 0 fanBranchRadius := by
  ext E
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hE
    rw [mem_spectralGraph_iff, inSpectralGraph_iff, fanPoly_natDegree] at hE
    obtain ⟨_, _, heq⟩ := hE
    have hcard : (fanPoly E).roots.card = 3 := by
      rw [IsAlgClosed.card_roots_eq_natDegree, fanPoly_natDegree]
    have hlen : (fanPoly E).roots.toList.length = 3 := by
      rw [Multiset.length_toList, hcard]
    rcases List.length_eq_three.mp hlen with ⟨z₁, z₂, z₃, hl⟩
    have hroots_raw : (fanPoly E).roots = {z₁, z₂, z₃} := by
      rw [← Multiset.coe_toList (fanPoly E).roots, hl]; rfl
    have hex_ord : ∃ β₁ β₂ β₃ : ℂ,
        (fanPoly E).roots = {β₁, β₂, β₃} ∧ ‖β₁‖ ≤ ‖β₂‖ ∧ ‖β₂‖ ≤ ‖β₃‖ := by
      rcases le_total ‖z₁‖ ‖z₂‖ with h12 | h21
      · rcases le_total ‖z₂‖ ‖z₃‖ with h23 | h32
        · exact ⟨z₁, z₂, z₃, hroots_raw, h12, h23⟩
        · rcases le_total ‖z₁‖ ‖z₃‖ with h13 | h31
          · exact ⟨z₁, z₃, z₂, by rw [hroots_raw, multiset_triple_swap23], h13, h32⟩
          · exact ⟨z₃, z₁, z₂, by rw [hroots_raw, multiset_triple_swap23, multiset_triple_swap12],
              h31, h12⟩
      · rcases le_total ‖z₁‖ ‖z₃‖ with h13 | h31
        · exact ⟨z₂, z₁, z₃, by rw [hroots_raw, multiset_triple_swap12], h21, h13⟩
        · rcases le_total ‖z₂‖ ‖z₃‖ with h23 | h32
          · exact ⟨z₂, z₃, z₁, by rw [hroots_raw, multiset_triple_swap12, multiset_triple_swap23],
              h23, h31⟩
          · exact ⟨z₃, z₂, z₁, by
              rw [hroots_raw, multiset_triple_swap12, multiset_triple_swap23,
                multiset_triple_swap12], h32, h21⟩
    rcases hex_ord with ⟨β₁, β₂, β₃, hroots, h12, h23⟩
    have hsort := fan_sortedRootNorms_triple hroots h12 h23
    have hr_eq : ‖β₁‖ = ‖β₂‖ := by simpa [nthRootNorm_def, hsort] using heq
    have hfac : fanPoly E = (X - C β₁) * (X - C β₂) * (X - C β₃) := by
      have h := Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits _)
        (Polynomial.Monic.def.mpr (fanPoly_leadingCoeff E))
      rw [h, hroots]; simp [mul_assoc]
    have hvieta : β₁ + β₂ + β₃ = 0 ∧ β₁ * β₂ + β₂ * β₃ + β₃ * β₁ = -E ∧ β₁ * β₂ * β₃ = -1 := by
      have hpoly : X ^ 3 - C E * X + 1 =
          X ^ 3 - C (β₁ + β₂ + β₃) * X ^ 2 + C (β₁ * β₂ + β₂ * β₃ + β₃ * β₁) * X -
            C (β₁ * β₂ * β₃) := by
        rw [← fanPoly_def, hfac]; simp only [map_add, map_mul]; ring
      have hc2 := congrArg (fun p : ℂ[X] => p.coeff 2) hpoly
      have hc1 := congrArg (fun p : ℂ[X] => p.coeff 1) hpoly
      have hc0 := congrArg (fun p : ℂ[X] => p.coeff 0) hpoly
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        coeff_one] at hc2 hc1 hc0
      norm_num at hc2 hc1 hc0
      refine ⟨by linear_combination hc2, by linear_combination -hc1, by linear_combination hc0⟩
    rcases hvieta with ⟨hv1, hv2, hv3⟩
    have hβ3 : β₃ = -(β₁ + β₂) := by linear_combination hv1
    have hrel : β₁ * β₂ * (β₁ + β₂) = 1 := by linear_combination -hv3 + β₁ * β₂ * hβ3
    have hEeq : E = (β₁ + β₂) ^ 2 - β₁ * β₂ := by
      have h1 : β₁ * β₂ + β₂ * -(β₁ + β₂) + -(β₁ + β₂) * β₁ = -E := by rw [← hβ3]; exact hv2
      linear_combination h1
    set r : ℝ := ‖β₁‖
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      have hβ10 : β₁ = 0 := norm_eq_zero.mp hr0
      rw [hβ10, zero_mul, zero_mul] at hv3; norm_num at hv3
    have hβ1c : β₁ * starRingEnd ℂ β₁ = (r : ℂ) ^ 2 := by
      rw [mul_comm, Complex.conj_mul']
    have hβ2c : β₂ * starRingEnd ℂ β₂ = (r : ℂ) ^ 2 := by
      rw [mul_comm, Complex.conj_mul', ← hr_eq]
    have hconj_rel : starRingEnd ℂ β₁ * starRingEnd ℂ β₂ *
        (starRingEnd ℂ β₁ + starRingEnd ℂ β₂) = 1 := by
      have := congrArg (starRingEnd ℂ) hrel
      simpa [map_mul, map_add] using this
    have hprod_sq : (β₁ * β₂) ^ 2 = (r : ℂ) ^ 6 * (β₁ + β₂) := by
      have h1 := congrArg (· * (β₁ * β₂) ^ 2) hconj_rel
      have h2 : starRingEnd ℂ β₁ * starRingEnd ℂ β₂ *
          (starRingEnd ℂ β₁ + starRingEnd ℂ β₂) * (β₁ * β₂) ^ 2 =
          (β₁ * starRingEnd ℂ β₁) * (β₂ * starRingEnd ℂ β₂) *
            ((β₁ * starRingEnd ℂ β₁) * β₂ + (β₂ * starRingEnd ℂ β₂) * β₁) := by ring
      rw [h2, hβ1c, hβ2c, one_mul] at h1
      linear_combination -h1
    have hcube : (β₁ * β₂) ^ 3 = ((r : ℂ) ^ 2) ^ 3 := by
      have h1 := congrArg (· * (β₁ * β₂)) hprod_sq
      have h2 : (r : ℂ) ^ 6 * (β₁ + β₂) * (β₁ * β₂) =
          (r : ℂ) ^ 6 * (β₁ * β₂ * (β₁ + β₂)) := by ring
      rw [h2, hrel, mul_one] at h1
      linear_combination h1
    have hfac3 : (β₁ * β₂ - (r : ℂ) ^ 2) *
        (β₁ * β₂ - fanOmega * (r : ℂ) ^ 2) *
        (β₁ * β₂ - fanOmega ^ 2 * (r : ℂ) ^ 2) = 0 := by
      have hw := fanOmega_sq_add_add_one
      have hw3 := fanOmega_cube
      linear_combination hcube +
        ((β₁ * β₂) ^ 2 * (r : ℂ) ^ 2 - (β₁ * β₂) * ((r : ℂ) ^ 2) ^ 2) * (-hw) +
        (β₁ * β₂ * (r : ℂ) ^ 4 - ((r : ℂ) ^ 2) ^ 3) * hw3
    have hm : ∃ m : Fin 3, β₁ * β₂ = fanOmega ^ (m : ℕ) * (r : ℂ) ^ 2 := by
      rcases mul_eq_zero.mp hfac3 with h12' | h3'
      · rcases mul_eq_zero.mp h12' with h1' | h2'
        · exact ⟨0, by simp [sub_eq_zero.mp h1']⟩
        · exact ⟨1, by simp [sub_eq_zero.mp h2']⟩
      · exact ⟨2, by simp [sub_eq_zero.mp h3']⟩
    rcases hm with ⟨m, hbm⟩
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hrc : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
    have hwm_ne : fanOmega ^ (m : ℕ) ≠ 0 := pow_ne_zero _ (by
      intro h0; have := fanOmega_cube; rw [h0] at this; norm_num at this)
    have hsum_val : β₁ + β₂ = fanOmega ^ (2 * (m : ℕ)) / (r : ℂ) ^ 2 := by
      apply mul_left_cancel₀ (mul_ne_zero hwm_ne hrc)
      have h3m : fanOmega ^ (m : ℕ) * fanOmega ^ (2 * (m : ℕ)) = 1 := by
        rw [← pow_add, show (m : ℕ) + 2 * (m : ℕ) = 3 * (m : ℕ) by ring, pow_mul, fanOmega_cube,
          one_pow]
      calc fanOmega ^ (m : ℕ) * (r : ℂ) ^ 2 * (β₁ + β₂)
          = β₁ * β₂ * (β₁ + β₂) := by rw [← hbm]
        _ = 1 := hrel
        _ = fanOmega ^ (m : ℕ) * (r : ℂ) ^ 2 * (fanOmega ^ (2 * (m : ℕ)) / (r : ℂ) ^ 2) := by
            field_simp [hr_ne]; exact h3m.symm
    have hE_form : E = fanOmega ^ (m : ℕ) * ((r⁻¹ ^ 4 - r ^ 2 : ℝ) : ℂ) := by
      rw [hEeq, hsum_val, hbm]
      have h4m : (fanOmega ^ (2 * (m : ℕ))) ^ 2 = fanOmega ^ (m : ℕ) := by
        rw [← pow_mul, show 2 * (m : ℕ) * 2 = 3 * (m : ℕ) + (m : ℕ) by ring, pow_add, pow_mul,
          fanOmega_cube, one_pow, one_mul]
      rw [div_pow, h4m]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
    have hnorm_sum : ‖β₁ + β₂‖ = r⁻¹ ^ 2 := by
      rw [hsum_val, norm_div, norm_pow, norm_fanOmega, one_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, one_div, inv_pow]
    have hr_le_one : r ≤ 1 := by
      have h1 : r ≤ r⁻¹ ^ 2 := by
        calc r = ‖β₂‖ := hr_eq
          _ ≤ ‖β₃‖ := h23
          _ = ‖β₁ + β₂‖ := by rw [hβ3, norm_neg]
          _ = r⁻¹ ^ 2 := hnorm_sum
      have h2 : r ^ 3 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
        field_simp [hr_pos.ne'] at this
        linarith
      nlinarith [sq_nonneg (r - 1), hr_pos]
    have hhalf_le : (1 / 2 : ℝ) ≤ r ^ 3 := by
      have h1 : r⁻¹ ^ 2 ≤ 2 * r := by
        calc r⁻¹ ^ 2 = ‖β₁ + β₂‖ := hnorm_sum.symm
          _ ≤ ‖β₁‖ + ‖β₂‖ := norm_add_le β₁ β₂
          _ = 2 * r := by rw [← hr_eq]; ring
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
      field_simp [hr_pos.ne'] at this
      linarith
    refine ⟨m, r⁻¹ ^ 4 - r ^ 2, ⟨?_, ?_⟩, hE_form.symm⟩
    · have h1 : r ^ 6 ≤ 1 := pow_le_one₀ hr_pos.le hr_le_one
      have h2 : r ^ 2 ≤ r⁻¹ ^ 4 := by
        have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg hr_pos.le 4))
        field_simp [hr_pos.ne'] at this ⊢
        linarith
      linarith
    · set u : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
      have hu_cube : u ^ 3 = 1 / 2 := by
        have := Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show 3 ≠ 0 by norm_num)
        simpa [u, one_div] using this
      have hu_le_r : u ≤ r := by
        by_contra hlt
        have : r ^ 3 < u ^ 3 :=
          pow_lt_pow_left₀ (not_le.mp hlt) hr_pos.le (show 3 ≠ 0 by norm_num)
        linarith
      have hbr_eq : u⁻¹ ^ 4 - u ^ 2 = fanBranchRadius := by
        rw [fanBranchRadius_eq_three_u_sq]
        have h6 : u ^ 6 = 1 / 4 := by
          rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hu_cube]; norm_num
        field_simp [hu_pos.ne']
        linear_combination -4 * h6
      rw [← hbr_eq]
      have hinv : r⁻¹ ^ 4 ≤ u⁻¹ ^ 4 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) ((inv_le_inv₀ hr_pos hu_pos).mpr hu_le_r) 4
      have hsq : u ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le_r 2
      linarith
  · rintro ⟨m, ξ, hξ, rfl⟩
    have hz3 : fanOmega ^ (m : ℕ) * (ξ : ℂ) ∈ spectralGraph 1 fanPoly ↔
        (ξ : ℂ) ∈ spectralGraph 1 fanPoly := by
      simp [mem_spectralGraph_iff, inSpectralGraph_iff, fanPoly_natDegree, nthRootNorm_def,
        sortedRootNorms_fanPoly_z3_pow]
    rw [hz3, mem_spectralGraph_iff, inSpectralGraph_iff, fanPoly_natDegree]
    refine ⟨le_rfl, by norm_num, ?_⟩
    set β : Fin 3 → ℂ := fun j =>
      fanOmega ^ (j : ℕ) * (fanCPlus ξ : ℂ) +
      fanOmega ^ (((0 : Fin 3) - j : Fin 3) : ℕ) * (fanCMinus ξ : ℂ)
    have hroots : (fanPoly (ξ : ℂ)).roots = {β 0, β 1, β 2} :=
      fan_roots_eq_of_eq_prod_three (fanPoly_factor_branch_zero hξ)
    have hnorms := norm_branch_roots_zero hξ
    have hroots' : (fanPoly (ξ : ℂ)).roots = {β 1, β 2, β 0} := by
      rw [hroots, multiset_triple_swap12, multiset_triple_swap23]
    have hs := fan_sortedRootNorms_triple hroots' hnorms.2.1.symm.le
      (by rw [hnorms.2.1]; exact hnorms.2.2.2)
    rw [nthRootNorm_def, nthRootNorm_def, hs]
    exact hnorms.2.1.symm

/-- At the junction point `E = 0`, `fanPoly 0 = X³ + 1` has three distinct roots `-1, -ω, -ω²`,
all of modulus `1` and all lying on `gbz 1 fanPoly`. -/
theorem fan_junction_zero :
    (0 : ℂ) ∈ spectralGraph 1 fanPoly ∧
    (∀ j : Fin 3, (fanPoly 0).IsRoot (-fanOmega ^ (j : ℕ)) ∧
      -fanOmega ^ (j : ℕ) ∈ gbz 1 fanPoly ∧ ‖-fanOmega ^ (j : ℕ)‖ = 1) ∧
    Function.Injective (fun j : Fin 3 => -fanOmega ^ (j : ℕ)) := by
  have h0G : (0 : ℂ) ∈ spectralGraph 1 fanPoly := by
    rw [fan_spectralGraph]
    exact Set.mem_iUnion.mpr ⟨0, 0, ⟨le_rfl, fanBranchRadius_pos.le⟩, by simp⟩
  have hroots : (fanPoly 0).roots = {-1, -fanOmega, -fanOmega ^ 2} := by
    apply fan_roots_eq_of_eq_prod_three
    rw [fanPoly_def]
    simp only [map_zero, zero_mul, sub_zero]
    have hw := fanOmega_sq_add_add_one
    have hw3 := fanOmega_cube
    have h1 : (X - C (-1 : ℂ)) * (X - C (-fanOmega)) * (X - C (-fanOmega ^ 2)) =
        X ^ 3 + C (1 + fanOmega + fanOmega ^ 2) * X ^ 2 +
          C (fanOmega + fanOmega ^ 2 + fanOmega ^ 3) * X + C (fanOmega ^ 3) := by
      simp only [map_add, map_neg, map_one, map_pow]; ring
    rw [h1, show 1 + fanOmega + fanOmega ^ 2 = 0 by linear_combination hw,
      show fanOmega + fanOmega ^ 2 + fanOmega ^ 3 = 0 by linear_combination hw + hw3, hw3]
    simp
  have hsort : sortedRootNorms (fanPoly 0) = [1, 1, 1] := by
    have h := fan_sortedRootNorms_triple hroots
      (by simp [norm_fanOmega]) (by simp [norm_fanOmega])
    simpa [norm_fanOmega] using h
  refine ⟨h0G, fun j => ?_, ?_⟩
  · have hnorm : ‖-fanOmega ^ (j : ℕ)‖ = 1 := by simp [norm_fanOmega]
    have hroot : (fanPoly 0).IsRoot (-fanOmega ^ (j : ℕ)) := by
      rw [Polynomial.IsRoot, fanPoly_def]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
        zero_mul, sub_zero]
      rw [neg_pow, ← pow_mul, mul_comm (j : ℕ) 3, pow_mul, fanOmega_cube, one_pow]
      norm_num
    refine ⟨hroot, ?_, hnorm⟩
    rw [mem_gbz_iff]
    exact ⟨0, h0G, hroot, by simp [nthRootNorm_def, hsort, hnorm]⟩
  · intro i j hij
    have hw_ne1 : fanOmega ≠ 1 := by
      intro h1
      have him := congrArg Complex.im h1
      rw [fanOmega_eq] at him; simp at him
    have hw_ne2 : fanOmega ≠ fanOmega ^ 2 := by
      intro h1
      have him := congrArg Complex.im h1
      rw [fanOmega_sq_eq, fanOmega_eq] at him; simp at him
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hw2_ne1 : fanOmega ^ 2 ≠ 1 := by
      intro h1
      have := congrArg (· * fanOmega) h1
      rw [← pow_succ, fanOmega_cube, one_mul] at this
      exact hw_ne1 this.symm
    have hij' : fanOmega ^ (i : ℕ) = fanOmega ^ (j : ℕ) := neg_inj.mp hij
    fin_cases i <;> fin_cases j <;> simp only [pow_zero, pow_one] at hij'
    · rfl
    · exact absurd hij'.symm hw_ne1
    · exact absurd hij'.symm hw2_ne1
    · exact absurd hij' hw_ne1
    · rfl
    · exact absurd hij' hw_ne2
    · exact absurd hij' hw2_ne1
    · exact absurd hij'.symm hw_ne2
    · rfl

/-! ### Linear Density of States (SM `\label{eqSM:dosA_z3}`) and Endpoint Divergence -/

private lemma fanPoly_conj_potential (E : ℂ) :
    localPotential 1 (fanPoly (starRingEnd ℂ E)) = localPotential 1 (fanPoly E) := by
  have hroots : (fanPoly (starRingEnd ℂ E)).roots = (fanPoly E).roots.map (starRingEnd ℂ) := by
    have hsplit := Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits _)
      (Polynomial.Monic.def.mpr (fanPoly_leadingCoeff E))
    have hmap : fanPoly (starRingEnd ℂ E) = (fanPoly E).map (starRingEnd ℂ) := by
      rw [fanPoly_def, fanPoly_def]; simp
    have hfac : fanPoly (starRingEnd ℂ E) =
        (((fanPoly E).roots.map (starRingEnd ℂ)).map fun a => X - C a).prod := by
      conv_lhs => rw [hmap, hsplit, Polynomial.map_multiset_prod, Multiset.map_map]
      rw [Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun a _ => by simp
    rw [hfac, Polynomial.roots_multiset_prod_X_sub_C]
  have hs : sortedRootNorms (fanPoly (starRingEnd ℂ E)) = sortedRootNorms (fanPoly E) := by
    apply fan_sortedRootNorms_eq_of_perm
    · rw [hroots, Multiset.map_map, sortedRootNorms_coe]
      exact Multiset.map_congr rfl fun z _ => (Complex.norm_conj z).symm
    · exact sortedRootNorms_pairwise (fanPoly E)
  rw [localPotential_def, localPotential_def, fanPoly_leadingCoeff, fanPoly_leadingCoeff, hs]

private lemma fanPoly_localPotential_eq_neg_log_min (E : ℂ) :
    localPotential 1 (fanPoly E) = -Real.log (nthRootNorm (fanPoly E) 0) := by
  have hlen : (sortedRootNorms (fanPoly E)).length = 3 := by
    rw [length_sortedRootNorms, fanPoly_natDegree]
  rcases List.length_eq_three.mp hlen with ⟨r₀, r₁, r₂, hs⟩
  have hprod : r₀ * r₁ * r₂ = 1 := by
    have hcard : (fanPoly E).roots.card = 3 := by
      rw [IsAlgClosed.card_roots_eq_natDegree, fanPoly_natDegree]
    rcases List.length_eq_three.mp (by rw [Multiset.length_toList, hcard]) with ⟨z₁, z₂, z₃, hl⟩
    have hroots : (fanPoly E).roots = {z₁, z₂, z₃} := by
      rw [← Multiset.coe_toList (fanPoly E).roots, hl]; rfl
    have hcoeff0 := Polynomial.Splits.coeff_zero_eq_prod_roots_of_monic (IsAlgClosed.splits _)
      (Polynomial.Monic.def.mpr (fanPoly_leadingCoeff E))
    have hc0 : (fanPoly E).coeff 0 = 1 := by
      rw [fanPoly_def]; simp [Polynomial.coeff_X_pow]
    rw [hc0, fanPoly_natDegree, hroots] at hcoeff0
    have hzprod : ‖z₁‖ * ‖z₂‖ * ‖z₃‖ = 1 := by
      have h1 : ‖(1 : ℂ)‖ = ‖((-1 : ℂ) ^ 3 * (z₁ * (z₂ * z₃)))‖ := by
        have h2 : ({z₁, z₂, z₃} : Multiset ℂ).prod = z₁ * (z₂ * z₃) := by simp
        rw [← h2]; exact congrArg (‖·‖) hcoeff0
      simpa [norm_mul, norm_pow, mul_assoc] using h1.symm
    have hperm : ([r₀, r₁, r₂] : Multiset ℝ) = {‖z₁‖, ‖z₂‖, ‖z₃‖} := by
      rw [← hs, sortedRootNorms_coe, hroots]; rfl
    have hmp := congrArg Multiset.prod hperm
    simp only [Multiset.prod_coe, List.prod_cons, List.prod_nil, mul_one,
      Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hmp
    linarith [hmp, hzprod]
  have hr_pos : 0 < r₀ ∧ 0 < r₁ ∧ 0 < r₂ := by
    have h0 : 0 ≤ r₀ := sortedRootNorms_nonneg (fanPoly E) (by rw [hs]; simp)
    have h1 : 0 ≤ r₁ := sortedRootNorms_nonneg (fanPoly E) (by rw [hs]; simp)
    have h2 : 0 ≤ r₂ := sortedRootNorms_nonneg (fanPoly E) (by rw [hs]; simp)
    refine ⟨lt_of_le_of_ne h0 fun h => by rw [← h] at hprod; norm_num at hprod,
      lt_of_le_of_ne h1 fun h => by rw [← h] at hprod; norm_num at hprod,
      lt_of_le_of_ne h2 fun h => by rw [← h] at hprod; norm_num at hprod⟩
  have hlog : Real.log r₀ + Real.log r₁ + Real.log r₂ = 0 := by
    rw [← Real.log_mul hr_pos.1.ne' hr_pos.2.1.ne',
      ← Real.log_mul (mul_pos hr_pos.1 hr_pos.2.1).ne' hr_pos.2.2.ne', hprod, Real.log_one]
  rw [localPotential_def, fanPoly_leadingCoeff, nthRootNorm_def, hs]
  simp only [norm_one, Real.log_one, zero_add, List.drop_succ_cons, List.drop_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero]
  linarith

/-- Exact linear density of states of the fan model on each open branch
`E = ω^m ξ` (`0 < ξ < 3 / 4^{1/3}`). -/
theorem fan_linearDOS (m : Fin 3) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo 0 fanBranchRadius) :
    let E : ℂ := fanOmega ^ (m : ℕ) * (ξ : ℂ)
    let nPlus : ℂ := I * fanOmega ^ (m : ℕ)
    let nMinus : ℂ := -I * fanOmega ^ (m : ℕ)
    HasLinearDOS (fun z => localPotential 1 (fanPoly z)) E nPlus nMinus
      (Real.sqrt 3 / (12 * Real.pi) *
        (1 / (fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ)) *
        (1 / 4 - ‖E‖ ^ 3 / 27) ^ (-(1 : ℝ) / 2)) := by
  intro E nPlus nMinus
  have hξ_icc : ξ ∈ Set.Icc 0 fanBranchRadius := ⟨hξ.1.le, hξ.2.le⟩
  have hnormE : ‖E‖ = ξ := by
    simp [E, norm_pow, norm_fanOmega, Complex.norm_real, Real.norm_of_nonneg hξ.1.le]
  rw [hnormE]
  -- Reduce to m = 0 by ℤ₃-symmetry
  suffices h0 : HasLinearDOS (fun z => localPotential 1 (fanPoly z)) (ξ : ℂ) I (-I)
      (Real.sqrt 3 / (12 * Real.pi) *
        (1 / (fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ)) *
        (1 / 4 - ξ ^ 3 / 27) ^ (-(1 : ℝ) / 2)) by
    rw [hasLinearDOS_iff] at h0 ⊢
    rcases h0 with ⟨dP, dM, hdP, hdM, hval⟩
    refine ⟨dP, dM, ?_, ?_, hval⟩
    · rw [hasOneSidedDeriv_iff] at hdP ⊢
      refine hdP.congr fun ε => ?_
      have he1 : E + (ε : ℂ) * nPlus = fanOmega ^ (m : ℕ) * ((ξ : ℂ) + (ε : ℂ) * I) := by
        simp [E, nPlus]; ring
      rw [he1]
      simp only [E, localPotential_def, fanPoly_leadingCoeff, sortedRootNorms_fanPoly_z3_pow]
    · rw [hasOneSidedDeriv_iff] at hdM ⊢
      refine hdM.congr fun ε => ?_
      have he1 : E + (ε : ℂ) * nMinus = fanOmega ^ (m : ℕ) * ((ξ : ℂ) + (ε : ℂ) * (-I)) := by
        simp [E, nMinus]; ring
      rw [he1]
      simp only [E, localPotential_def, fanPoly_leadingCoeff, sortedRootNorms_fanPoly_z3_pow]
  -- Work on the real branch E = ξ ∈ (0, fanBranchRadius)
  have hD_pos : 0 < 1 / 4 - ξ ^ 3 / 27 := by
    have h1 : ξ ^ 3 < fanBranchRadius ^ 3 := pow_lt_pow_left₀ hξ.2 hξ.1.le (show 3 ≠ 0 by norm_num)
    rw [fanBranchRadius_cube] at h1; linarith
  set d : ℝ := Real.sqrt (1 / 4 - ξ ^ 3 / 27)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
  have hd_lt : d < 1 / 2 := by
    have h1 : 1 / 4 - ξ ^ 3 / 27 < 1 / 4 := by linarith [pow_pos hξ.1 3]
    calc d < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt hD_pos.le h1
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set a : ℝ := -fanCPlus ξ
  set b : ℝ := -fanCMinus ξ
  have ha_cube : a ^ 3 = 1 / 2 - d := by
    rw [show a ^ 3 = -(fanCPlus ξ ^ 3) by simp only [a]; ring, fanCPlus_cube hξ_icc]; ring
  have hb_cube : b ^ 3 = 1 / 2 + d := by
    rw [show b ^ 3 = -(fanCMinus ξ ^ 3) by simp only [b]; ring, fanCMinus_cube ξ]; ring
  have ha_pos : 0 < a := by by_contra hle; nlinarith [sq_nonneg a]
  have hb_pos : 0 < b := by by_contra hle; nlinarith [sq_nonneg b]
  have hb_gt_a : a < b := by
    by_contra hle
    have : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb_pos.le (not_lt.mp hle) 3
    linarith
  have hab : a * b = ξ / 3 := by
    simpa [a, b, neg_mul_neg] using fanCPlus_mul_fanCMinus hξ_icc
  set β : Fin 3 → ℂ := fun j =>
    fanOmega ^ (j : ℕ) * (fanCPlus ξ : ℂ) +
    fanOmega ^ (((0 : Fin 3) - j : Fin 3) : ℕ) * (fanCMinus ξ : ℂ)
  have hroots0 : (fanPoly (ξ : ℂ)).roots = {β 0, β 1, β 2} :=
    fan_roots_eq_of_eq_prod_three (fanPoly_factor_branch_zero hξ_icc)
  have hisRoot0 : ∀ j : Fin 3, (fanPoly (ξ : ℂ)).IsRoot (β j) := by
    intro j; rw [← Polynomial.mem_roots (fanPoly_ne_zero _), hroots0]
    fin_cases j <;> simp
  have hnorms := norm_branch_roots_zero hξ_icc
  have hβ_ne0 : ∀ j : Fin 3, β j ≠ 0 := by
    intro j h0
    have hr := hisRoot0 j
    rw [Polynomial.IsRoot, fanPoly_def, h0] at hr; simp at hr
  have h01 : (((0 : Fin 3) - 1 : Fin 3) : ℕ) = 2 := by decide
  have h02 : (((0 : Fin 3) - 2 : Fin 3) : ℕ) = 1 := by decide
  have hβ1_re : (β 1).re = (a + b) / 2 := by
    dsimp only [β]; rw [h01]; simp only [Fin.val_one, pow_one]
    rw [fanOmega_sq_eq, fanOmega_eq]; simp [a, b]; ring
  have hβ1_im : (β 1).im = Real.sqrt 3 / 2 * (b - a) := by
    dsimp only [β]; rw [h01]; simp only [Fin.val_one, pow_one]
    rw [fanOmega_sq_eq, fanOmega_eq]; simp [a, b]; ring
  have hβ2_conj : β 2 = starRingEnd ℂ (β 1) := by
    dsimp only [β]; rw [h01, h02]
    simp only [Fin.val_one, Fin.val_two, pow_one, map_add, map_mul, map_pow,
      Complex.conj_ofReal, fanOmega_conj]
    have hw4 : (fanOmega ^ 2) ^ 2 = fanOmega := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, fanOmega_cube, one_mul, pow_one]
    rw [hw4]
  have hlt_norm : ‖β 1‖ < ‖β 0‖ := by
    have hsq : ‖β 1‖ ^ 2 < ‖β 0‖ ^ 2 := by
      rw [hnorms.1, hnorms.2.2.1]
      have : 0 < a * b := mul_pos ha_pos hb_pos
      simp only [a, b] at this ⊢; nlinarith
    nlinarith [norm_nonneg (β 1), norm_nonneg (β 0)]
  have h12_ne : β 1 ≠ β 2 := by
    intro h12
    have him := congrArg Complex.im h12
    rw [hβ2_conj, Complex.conj_im] at him
    have him_pos : 0 < (β 1).im := by rw [hβ1_im]; exact mul_pos (by positivity) (by linarith)
    linarith
  have h01_ne : β 0 ≠ β 1 := fun h => hlt_norm.ne' (by rw [h])
  have h02_ne : β 0 ≠ β 2 :=
    fun h => (show ‖β 2‖ < ‖β 0‖ by rw [hnorms.2.1]; exact hlt_norm).ne' (by rw [h])
  -- Compute w₁ = 3 β₁² - ξ explicitly
  set w₁ : ℂ := 3 * β 1 ^ 2 - (ξ : ℂ)
  have hw₁_re : w₁.re = -(3 / 2 : ℝ) * (b - a) ^ 2 := by
    simp only [w₁, Complex.sub_re, Complex.mul_re, sq, Complex.ofReal_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hβ1_re, hβ1_im]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination 3 * hab - (3 / 4) * (b - a) ^ 2 * h3
  have hw₁_im : w₁.im = (3 * Real.sqrt 3 / 2) * (b ^ 2 - a ^ 2) := by
    simp only [w₁, Complex.sub_im, Complex.mul_im, sq, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, sub_zero, hβ1_re, hβ1_im]
    ring
  have hw₁_nsq : Complex.normSq w₁ = 9 * (b - a) * (b ^ 3 - a ^ 3) := by
    rw [Complex.normSq_apply, hw₁_re, hw₁_im]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (9 / 4) * (b ^ 2 - a ^ 2) ^ 2 * h3
  have hw₁_ne : w₁ ≠ 0 := by
    intro h0
    have := congrArg Complex.normSq h0
    rw [hw₁_nsq, map_zero] at this
    have hba : 0 < b - a := by linarith
    have hbc : 0 < b ^ 3 - a ^ 3 := by linarith
    nlinarith
  have hw₂_eq : 3 * β 2 ^ 2 - (ξ : ℂ) = starRingEnd ℂ w₁ := by
    simp [w₁, hβ2_conj, map_ofNat]
  have hw₂_ne : 3 * β 2 ^ 2 - (ξ : ℂ) ≠ 0 := by
    rw [hw₂_eq]; exact (_root_.map_ne_zero _).mpr hw₁_ne
  have hw₀_ne : 3 * β 0 ^ 2 - (ξ : ℂ) ≠ 0 := by
    have h0 : β 0 = ((-(a + b) : ℝ) : ℂ) := by simp [β, a, b]; ring
    rw [h0]
    intro heq
    have hre := congrArg Complex.re heq
    simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, mul_zero, zero_mul, sub_zero] at hre
    have : 3 * (a + b) ^ 2 - ξ = 3 * (a ^ 2 + a * b + b ^ 2) := by linear_combination 3 * hab
    nlinarith [sq_pos_of_pos ha_pos, sq_pos_of_pos hb_pos, mul_pos ha_pos hb_pos]
  -- Local inverses of h(z) = z² + z⁻¹ at β₀, β₁, β₂
  set h : ℂ → ℂ := fun z => z ^ 2 + z⁻¹
  have hd_h : ∀ j : Fin 3, HasStrictDerivAt h ((3 * β j ^ 2 - (ξ : ℂ)) / β j) (β j) := by
    intro j
    have hne := hβ_ne0 j
    have h1 : HasStrictDerivAt (fun z : ℂ => z ^ 2) (2 * β j) (β j) := by
      simpa using hasStrictDerivAt_pow 2 (β j)
    have h2 : HasStrictDerivAt (fun z : ℂ => z⁻¹) (-(β j ^ 2)⁻¹) (β j) :=
      hasStrictDerivAt_inv hne
    convert h1.add h2 using 1
    have hr := hisRoot0 j
    rw [Polynomial.IsRoot, fanPoly_def] at hr
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hr
    field_simp [hne]; linear_combination hr
  have hh_val : ∀ j : Fin 3, h (β j) = (ξ : ℂ) := by
    intro j
    have hr := hisRoot0 j
    rw [Polynomial.IsRoot, fanPoly_def] at hr
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hr
    simp only [h]; field_simp [hβ_ne0 j]; linear_combination hr
  have hdj_ne : ∀ j : Fin 3, (3 * β j ^ 2 - (ξ : ℂ)) / β j ≠ 0 := by
    intro j; apply div_ne_zero _ (hβ_ne0 j)
    fin_cases j
    · exact hw₀_ne
    · exact hw₁_ne
    · exact hw₂_ne
  set g : Fin 3 → ℂ → ℂ := fun j => (hd_h j).localInverse h _ (β j) (hdj_ne j)
  have hg0 : ∀ j : Fin 3, g j (ξ : ℂ) = β j := fun j => by
    rw [← hh_val j]; exact fan_localInverse_apply (hd_h j) (hdj_ne j)
  have hdg : ∀ j : Fin 3, HasDerivAt (g j) (β j / (3 * β j ^ 2 - (ξ : ℂ))) (ξ : ℂ) := by
    intro j
    have h1 := ((hd_h j).to_localInverse (hdj_ne j)).hasDerivAt
    rw [hh_val j] at h1
    convert h1 using 1; field_simp [hβ_ne0 j]
  set α : ℝ := Real.sqrt 3 / (12 * (a ^ 2 - a * b + b ^ 2) * d)
  have hden_pos : 0 < a ^ 2 - a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a - b), mul_pos ha_pos hb_pos]
  have hα_pos : 0 < α := by positivity
  have hα_eq : (I / w₁).re = α := by
    rw [Complex.div_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_div, zero_add,
      hw₁_im, hw₁_nsq]
    have hsum : a + b = 1 / (a ^ 2 - a * b + b ^ 2) := by
      have h1 : a ^ 3 + b ^ 3 = 1 := by linarith
      rw [eq_div_iff hden_pos.ne']
      linear_combination h1
    have hdiff : b ^ 3 - a ^ 3 = 2 * d := by linarith
    have hba_ne : b - a ≠ 0 := by linarith
    rw [hdiff, show b ^ 2 - a ^ 2 = (b - a) * (a + b) by ring, hsum]
    simp only [α]
    field_simp [hba_ne, hden_pos.ne', hd_pos.ne']
    ring
  have hlog1 : HasDerivAt (fun ε : ℝ => Real.log ‖g 1 ((ξ : ℂ) + (ε : ℂ) * I)‖) α 0 := by
    have := fan_hasDerivAt_log_norm_comp (hdg 1) (by rw [hg0 1]; exact hβ_ne0 1) (v := I)
    convert this using 1
    rw [hg0 1, ← hα_eq]
    congr 1
    simp only [w₁]; field_simp [hβ_ne0 1, hw₁_ne]
  have hlog2 : HasDerivAt (fun ε : ℝ => Real.log ‖g 2 ((ξ : ℂ) + (ε : ℂ) * I)‖) (-α) 0 := by
    have := fan_hasDerivAt_log_norm_comp (hdg 2) (by rw [hg0 2]; exact hβ_ne0 2) (v := I)
    convert this using 1
    rw [hg0 2, ← hα_eq]
    have hsimp : β 2 / (3 * β 2 ^ 2 - (ξ : ℂ)) * I / β 2 = I / starRingEnd ℂ w₁ := by
      rw [hw₂_eq]; field_simp [hβ_ne0 2, (_root_.map_ne_zero _).mpr hw₁_ne]
    rw [hsimp, Complex.div_re, Complex.div_re, Complex.I_re, Complex.I_im,
      Complex.conj_im, Complex.normSq_conj]
    ring
  have hEv : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      localPotential 1 (fanPoly ((ξ : ℂ) + (ε : ℂ) * I)) =
        -Real.log ‖g 2 ((ξ : ℂ) + (ε : ℂ) * I)‖ := by
    set φ : ℝ → ℂ := fun ε => (ξ : ℂ) + (ε : ℂ) * I
    have hφ0 : φ 0 = (ξ : ℂ) := by simp [φ]
    have hcont : ContinuousAt φ 0 := by fun_prop
    have hcg : ∀ j : Fin 3, ContinuousAt (fun ε : ℝ => g j (φ ε)) 0 := fun j =>
      (show ContinuousAt (g j) (φ 0) by rw [hφ0]; exact (hdg j).continuousAt).comp hcont
    have hinv : ∀ j : Fin 3, ∀ᶠ ε : ℝ in nhds 0, h (g j (φ ε)) = φ ε := fun j =>
      hcont.eventually (by rw [hφ0, ← hh_val j]; exact (hd_h j).eventually_right_inverse (hdj_ne j))
    have hne : ∀ j : Fin 3, ∀ᶠ ε : ℝ in nhds 0, g j (φ ε) ≠ 0 :=
      fun j => (hcg j).eventually_ne (by simpa [hφ0, hg0 j] using hβ_ne0 j)
    have hdist01 : ∀ᶠ ε : ℝ in nhds 0, g 0 (φ ε) ≠ g 1 (φ ε) :=
      (((hcg 0).sub (hcg 1)).eventually (isOpen_ne.mem_nhds (by
        simpa [hφ0, hg0, sub_ne_zero] using h01_ne))).mono fun _ h => sub_ne_zero.mp h
    have hdist02 : ∀ᶠ ε : ℝ in nhds 0, g 0 (φ ε) ≠ g 2 (φ ε) :=
      (((hcg 0).sub (hcg 2)).eventually (isOpen_ne.mem_nhds (by
        simpa [hφ0, hg0, sub_ne_zero] using h02_ne))).mono fun _ h => sub_ne_zero.mp h
    have hdist12 : ∀ᶠ ε : ℝ in nhds 0, g 1 (φ ε) ≠ g 2 (φ ε) :=
      (((hcg 1).sub (hcg 2)).eventually (isOpen_ne.mem_nhds (by
        simpa [hφ0, hg0, sub_ne_zero] using h12_ne))).mono fun _ h => sub_ne_zero.mp h
    have hlt10 : ∀ᶠ ε : ℝ in nhds 0, ‖g 1 (φ ε)‖ < ‖g 0 (φ ε)‖ :=
      (((hcg 0).norm.sub (hcg 1).norm).eventually (Ioi_mem_nhds (a := (0 : ℝ)) (by
        simpa [hφ0, hg0, sub_pos] using hlt_norm))).mono fun _ hx => by
          change (0 : ℝ) < ‖g 0 (φ _)‖ - ‖g 1 (φ _)‖ at hx; linarith
    have hdiff : HasDerivAt
        (fun ε : ℝ => Real.log ‖g 1 (φ ε)‖ - Real.log ‖g 2 (φ ε)‖) (2 * α) 0 := by
      convert hlog1.sub hlog2 using 1; ring
    have hgt21 : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
        0 < Real.log ‖g 1 (φ ε)‖ - Real.log ‖g 2 (φ ε)‖ := by
      have hs := hdiff.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (by positivity))
      filter_upwards [hs, self_mem_nhdsWithin] with ε hε hε0
      have hv0 : Real.log ‖g 1 (φ 0)‖ - Real.log ‖g 2 (φ 0)‖ = 0 := by
        rw [hφ0, hg0 1, hg0 2, hnorms.2.1, sub_self]
      simp only [zero_add, hv0, sub_zero, smul_eq_mul] at hε
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hε0)).mp hε
    filter_upwards [nhdsWithin_le_nhds (hinv 0), nhdsWithin_le_nhds (hinv 1),
      nhdsWithin_le_nhds (hinv 2), nhdsWithin_le_nhds (hne 0), nhdsWithin_le_nhds (hne 1),
      nhdsWithin_le_nhds (hne 2), nhdsWithin_le_nhds hdist01, nhdsWithin_le_nhds hdist02,
      nhdsWithin_le_nhds hdist12, nhdsWithin_le_nhds hlt10, hgt21] with
      ε hi0 hi1 hi2 hn0 hn1 hn2 hd01 hd02 hd12 hlt10' hgt21'
    have hrt : ∀ j : Fin 3, h (g j (φ ε)) = φ ε → g j (φ ε) ≠ 0 →
        (fanPoly (φ ε)).IsRoot (g j (φ ε)) := by
      intro j hij hnj
      rw [Polynomial.IsRoot, fanPoly_def]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
      have := congrArg (· * g j (φ ε)) hij
      simp only [h] at this; field_simp [hnj] at this; linear_combination this
    have hroots := fan_roots_eq_triple_of_distinct (fanPoly_natDegree (φ ε))
      (fanPoly_ne_zero (φ ε))
      (hrt 2 hi2 hn2) (hrt 1 hi1 hn1) (hrt 0 hi0 hn0) hd12.symm hd02.symm hd01.symm
    have hle21 : ‖g 2 (φ ε)‖ ≤ ‖g 1 (φ ε)‖ :=
      le_of_lt ((Real.log_lt_log_iff (norm_pos_iff.mpr hn2) (norm_pos_iff.mpr hn1)).mp
        (by linarith))
    rw [fanPoly_localPotential_eq_neg_log_min, nthRootNorm_def,
      fan_sortedRootNorms_triple hroots hle21 hlt10'.le]
    simp [φ]
  have hPhi0 : localPotential 1 (fanPoly (ξ : ℂ)) =
      -Real.log ‖g 2 ((ξ : ℂ) + ((0 : ℝ) : ℂ) * I)‖ := by
    have hroots' : (fanPoly (ξ : ℂ)).roots = {β 2, β 1, β 0} := by
      rw [hroots0, multiset_triple_swap12, multiset_triple_swap23, multiset_triple_swap12]
    rw [fanPoly_localPotential_eq_neg_log_min, nthRootNorm_def,
      fan_sortedRootNorms_triple hroots' hnorms.2.1.le hlt_norm.le]
    simp [hg0 2]
  have hdPlus : HasOneSidedDeriv (fun z => localPotential 1 (fanPoly z)) (ξ : ℂ) I α := by
    have hneg : HasDerivAt (fun ε : ℝ => -Real.log ‖g 2 ((ξ : ℂ) + (ε : ℂ) * I)‖) α 0 := by
      convert hlog2.neg using 1; ring
    exact fan_hasOneSidedDeriv_of_eventually_eq hneg hPhi0 hEv
  have hdMinus : HasOneSidedDeriv (fun z => localPotential 1 (fanPoly z)) (ξ : ℂ) (-I) α := by
    rw [hasOneSidedDeriv_iff] at hdPlus ⊢
    refine hdPlus.congr fun ε => ?_
    have hc : starRingEnd ℂ ((ξ : ℂ) + (ε : ℂ) * (-I)) = (ξ : ℂ) + (ε : ℂ) * I := by
      simp [map_add, map_mul]
    rw [← fanPoly_conj_potential ((ξ : ℂ) + (ε : ℂ) * (-I)), hc]
  rw [hasLinearDOS_iff]
  refine ⟨α, α, hdPlus, hdMinus, ?_⟩
  have hrpow : (1 / 4 - ξ ^ 3 / 27) ^ (-(1 : ℝ) / 2) = d⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hD_pos.le,
      ← Real.sqrt_eq_rpow]
  have hden_eq : fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ =
      a ^ 2 - a * b + b ^ 2 := by simp only [a, b]; ring
  rw [hrpow, hden_eq]
  simp only [α]
  field_simp [Real.pi_ne_zero, hden_pos.ne', hd_pos.ne']
  ring

/-- The fan-model linear DOS diverges to `+∞` as `ξ → (3 / 4^{1/3})⁻`. -/
theorem fan_linearDOS_tendsto_top :
    Tendsto (fun ξ : ℝ =>
        Real.sqrt 3 / (12 * Real.pi) *
          (1 / (fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ)) *
          (1 / 4 - ξ ^ 3 / 27) ^ (-(1 : ℝ) / 2))
      (nhdsWithin fanBranchRadius (Set.Iio fanBranchRadius)) atTop := by
  have hc_plus : Continuous fanCPlus := by
    have heq : fanCPlus = fun r : ℝ =>
        -((1 / 2 - Real.sqrt (1 / 4 - r ^ 3 / 27)) ^ ((1 : ℝ) / 3)) := funext fanCPlus_def
    rw [heq]
    have h1 : Continuous (fun r : ℝ => 1 / 2 - Real.sqrt (1 / 4 - r ^ 3 / 27)) := by fun_prop
    exact (h1.rpow_const fun _ => Or.inr (by norm_num)).neg
  have hc_minus : Continuous fanCMinus := by
    have heq : fanCMinus = fun r : ℝ =>
        -((1 / 2 + Real.sqrt (1 / 4 - r ^ 3 / 27)) ^ ((1 : ℝ) / 3)) := funext fanCMinus_def
    rw [heq]
    have h1 : Continuous (fun r : ℝ => 1 / 2 + Real.sqrt (1 / 4 - r ^ 3 / 27)) := by fun_prop
    exact (h1.rpow_const fun _ => Or.inr (by norm_num)).neg
  set u : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hdisc0 : 1 / 4 - fanBranchRadius ^ 3 / 27 = 0 := by
    rw [fanBranchRadius_cube]; norm_num
  have hcp_val : fanCPlus fanBranchRadius = -u := by
    rw [fanCPlus_def, hdisc0, Real.sqrt_zero, sub_zero]
  have hcm_val : fanCMinus fanBranchRadius = -u := by
    rw [fanCMinus_def, hdisc0, Real.sqrt_zero, add_zero]
  have hpref : Tendsto (fun ξ : ℝ => Real.sqrt 3 / (12 * Real.pi) *
      (1 / (fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ)))
      (nhdsWithin fanBranchRadius (Set.Iio fanBranchRadius))
      (nhds (Real.sqrt 3 / (12 * Real.pi) * (1 / u ^ 2))) := by
    have hden_cont : ContinuousAt
        (fun ξ : ℝ => fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ)
        fanBranchRadius := by fun_prop
    have hden_val : fanCPlus fanBranchRadius ^ 2 + fanCMinus fanBranchRadius ^ 2 -
        fanCPlus fanBranchRadius * fanCMinus fanBranchRadius = u ^ 2 := by
      rw [hcp_val, hcm_val]; ring
    have hinv : ContinuousAt
        (fun ξ : ℝ => 1 / (fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ))
        fanBranchRadius :=
      continuousAt_const.div hden_cont (by rw [hden_val]; positivity)
    have hfull : Tendsto (fun ξ : ℝ => Real.sqrt 3 / (12 * Real.pi) *
        (1 / (fanCPlus ξ ^ 2 + fanCMinus ξ ^ 2 - fanCPlus ξ * fanCMinus ξ)))
        (nhdsWithin fanBranchRadius (Set.Iio fanBranchRadius))
        (nhds (Real.sqrt 3 / (12 * Real.pi) *
          (1 / (fanCPlus fanBranchRadius ^ 2 + fanCMinus fanBranchRadius ^ 2 -
            fanCPlus fanBranchRadius * fanCMinus fanBranchRadius)))) :=
      (continuousAt_const.mul hinv).tendsto.mono_left nhdsWithin_le_nhds
    simpa [hden_val] using hfull
  have hsing : Tendsto (fun ξ : ℝ => (1 / 4 - ξ ^ 3 / 27) ^ (-(1 : ℝ) / 2))
      (nhdsWithin fanBranchRadius (Set.Iio fanBranchRadius)) atTop := by
    have hsq : Tendsto (fun ξ : ℝ => Real.sqrt (1 / 4 - ξ ^ 3 / 27))
        (nhdsWithin fanBranchRadius (Set.Iio fanBranchRadius)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun ξ : ℝ => Real.sqrt (1 / 4 - ξ ^ 3 / 27)) fanBranchRadius := by
          fun_prop
        have hlim : Tendsto (fun ξ : ℝ => Real.sqrt (1 / 4 - ξ ^ 3 / 27))
            (nhdsWithin fanBranchRadius (Set.Iio fanBranchRadius))
            (nhds (Real.sqrt (1 / 4 - fanBranchRadius ^ 3 / 27))) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        rw [hdisc0, Real.sqrt_zero] at hlim
        exact hlim
      · have hpos : ∀ᶠ ξ : ℝ in nhdsWithin fanBranchRadius (Set.Iio fanBranchRadius), 0 < ξ :=
          nhdsWithin_le_nhds (Ioi_mem_nhds fanBranchRadius_pos)
        filter_upwards [hpos, self_mem_nhdsWithin] with ξ hξ0 hξb
        have h1 : ξ ^ 3 < fanBranchRadius ^ 3 :=
          pow_lt_pow_left₀ hξb hξ0.le (show 3 ≠ 0 by norm_num)
        rw [fanBranchRadius_cube] at h1
        exact Real.sqrt_pos.mpr (by linarith)
    refine hsq.inv_tendsto_nhdsGT_zero.congr' ?_
    have hpos : ∀ᶠ ξ : ℝ in nhdsWithin fanBranchRadius (Set.Iio fanBranchRadius), 0 < ξ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds fanBranchRadius_pos)
    filter_upwards [hpos, self_mem_nhdsWithin] with ξ hξ0 hξb
    have h1 : ξ ^ 3 < fanBranchRadius ^ 3 :=
      pow_lt_pow_left₀ hξb hξ0.le (show 3 ≠ 0 by norm_num)
    rw [fanBranchRadius_cube] at h1
    simp only [Pi.inv_apply]
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by linarith),
      ← Real.sqrt_eq_rpow]
  exact hpref.pos_mul_atTop (by positivity) hsing

end Papers.arxiv_2311_14921

end
