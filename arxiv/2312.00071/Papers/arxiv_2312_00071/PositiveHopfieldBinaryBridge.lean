module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.DiscreteCascadeProduct

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Binary Hypercube Overlap Bridge: Finite-`β` Factorization and `β̄ → ∞` Limit

Under standard Lean axioms, this module formalizes the finite-`β` binary hypercube factorization
and zero-temperature (`β̄ → ∞`) convergence (`eq:thm3eq5a1`–`eq:ovlpeq1`, `hopflrdt.tex:1525–1585`)
of Stojnic (*Studying Hopfield models via fully lifted random duality theory*,
`arXiv:2312.00071v1`):

- `finiteBetaZetaBin`, `finiteBetaPhiOpBin`, `finiteBetaOvlpPKernel`, and
  `finiteBetaOvlpPFormula`;
- `discreteOverlapX_hypercube_eq_finiteBetaOvlpP`: exact equality of the `n`-dimensional hypercube
  overlap `discreteOverlapX` at `β = βBar * √n` with `finiteBetaOvlpPFormula`;
- `tendsto_discreteOverlapX_hypercube_ovlpPFormula`: `β̄ → ∞` convergence to `ovlpPFormula`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-- Finite-`β` single-coordinate binary partition cascade `ζ^{(bin)}_{β̄}` (`eq:thm3eq5a1`). -/
@[expose] def finiteBetaZetaBin (βBar : ℝ) :
    ∀ (d : ℕ), (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → ℝ → ℝ
  | 0, _, c, h_comb => (2 * Real.cosh (βBar * h_comb)) ^ (c 0 / βBar)
  | d + 1, q, c, h_comb => ∫ z : ℝ,
      (finiteBetaZetaBin βBar d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
        (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) ∂(gaussianReal 0 1)

lemma finiteBetaZetaBin_zero (βBar : ℝ) (q c : Fin 2 → ℝ) (h_comb : ℝ) :
    finiteBetaZetaBin βBar 0 q c h_comb = (2 * Real.cosh (βBar * h_comb)) ^ (c 0 / βBar) := rfl

lemma finiteBetaZetaBin_succ (βBar : ℝ) (d : ℕ) (q c : Fin (d + 3) → ℝ) (h_comb : ℝ) :
    finiteBetaZetaBin βBar (d + 1) q c h_comb = ∫ z : ℝ,
      (finiteBetaZetaBin βBar d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
        (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) ∂(gaussianReal 0 1) :=
  rfl

/-- Finite-`β` single-coordinate binary level expectation operator `Φ^{(bin)}_{β̄}`. -/
@[expose] def finiteBetaPhiOpBin (βBar : ℝ) :
    ∀ (d : ℕ), (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → ℝ → (ℝ → ℝ) → ℝ
  | 0, _, _, h_comb, F => F h_comb
  | d + 1, q, c, h_comb, F => ∫ z : ℝ,
      ((finiteBetaZetaBin βBar d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        finiteBetaZetaBin βBar (d + 1) q c h_comb) *
        finiteBetaPhiOpBin βBar d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z) F ∂(gaussianReal 0 1)

lemma finiteBetaPhiOpBin_zero (βBar : ℝ) (q c : Fin 2 → ℝ) (h_comb : ℝ) (F : ℝ → ℝ) :
    finiteBetaPhiOpBin βBar 0 q c h_comb F = F h_comb := rfl

lemma finiteBetaPhiOpBin_succ (βBar : ℝ) (d : ℕ) (q c : Fin (d + 3) → ℝ) (h_comb : ℝ)
    (F : ℝ → ℝ) :
    finiteBetaPhiOpBin βBar (d + 1) q c h_comb F = ∫ z : ℝ,
      ((finiteBetaZetaBin βBar d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        finiteBetaZetaBin βBar (d + 1) q c h_comb) *
        finiteBetaPhiOpBin βBar d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z) F ∂(gaussianReal 0 1) :=
  rfl

/-- Finite-`β` inner kernel for `finiteBetaOvlpPFormula` (`eq:thm3eq5a1`). -/
@[expose] def finiteBetaOvlpPKernel (βBar : ℝ) :
    ∀ {d : ℕ}, (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → Fin d → ℝ → ℝ
  | 0, _, _, j, _ => Fin.elim0 j
  | d + 1, q, c, j, h_comb => Fin.lastCases
      ((finiteBetaPhiOpBin βBar (d + 1) q c h_comb (fun h ↦ Real.tanh (βBar * h))) ^ 2)
      (fun i : Fin d ↦ ∫ z : ℝ,
        ((finiteBetaZetaBin βBar d (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc)
            (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
          (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
          finiteBetaZetaBin βBar (d + 1) q c h_comb) *
          finiteBetaOvlpPKernel βBar (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc) i
            (h_comb + sflCk q (Fin.last d).castSucc * z) ∂(gaussianReal 0 1)) j

/-- Finite-`β` binary overlap formula `p̂_{j+2}^{(β̄)}` (`eq:thm3eq5a1`). -/
@[expose] def finiteBetaOvlpPFormula (d : ℕ) (q c : Fin (d + 2) → ℝ) (βBar : ℝ)
    (j : Fin d) : ℝ :=
  ∫ z_out : ℝ, finiteBetaOvlpPKernel βBar q c j (sflCk q (Fin.last d) * z_out) ∂(gaussianReal 0 1)

lemma finiteBetaOvlpPFormula_def (d : ℕ) (q c : Fin (d + 2) → ℝ) (βBar : ℝ) (j : Fin d) :
    finiteBetaOvlpPFormula d q c βBar j =
      ∫ z_out : ℝ, finiteBetaOvlpPKernel βBar q c j (sflCk q (Fin.last d) * z_out)
        ∂(gaussianReal 0 1) := rfl

private lemma sum_bool_exp_isingSpin (u : ℝ) :
    ∑ b : Bool, Real.exp (u * ProbabilityTheory.isingSpin b) = 2 * Real.cosh u := by
  rw [Fintype.sum_bool, ProbabilityTheory.isingSpin_def, ProbabilityTheory.isingSpin_def]
  simp only [ite_true, ite_false, mul_one, mul_neg, Bool.false_eq_true, Real.cosh_eq]; ring

private lemma sum_bool_exp_isingSpin_mul (u : ℝ) :
    ∑ b : Bool, Real.exp (u * ProbabilityTheory.isingSpin b) * ProbabilityTheory.isingSpin b =
      2 * Real.sinh u := by
  rw [Fintype.sum_bool, ProbabilityTheory.isingSpin_def, ProbabilityTheory.isingSpin_def]
  simp only [ite_true, ite_false, mul_one, mul_neg, Bool.false_eq_true, Real.sinh_eq]; ring

private lemma discreteCBin_rpow_hypercube {d n : ℕ} (hn : 0 < n)
    (e : Fin (2 ^ n) ≃ (Fin n → Bool)) (c_seq : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ)
    (βBar s : ℝ) (σ : Fin n → Bool) :
    (discreteCBin (hopfieldHypercubeVec n ∘ e) c_seq h (βBar * √(n : ℝ)) (e.symm σ)) ^ s =
      ∏ j : Fin n, Real.exp (s * (βBar * ∑ k : Fin (d + 1), c_seq k * h k j) *
        ProbabilityTheory.isingSpin (σ j)) := by
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [discreteCBin_def, Function.comp_apply, Equiv.apply_symm_apply, discreteD0Bin_def]
  have hD : (βBar * √(n : ℝ)) *
      ∑ j : Fin n, (∑ k : Fin (d + 1), c_seq k * h k j) * hopfieldHypercubeVec n σ j =
      ∑ j : Fin n, (βBar * ∑ k : Fin (d + 1), c_seq k * h k j) *
        ProbabilityTheory.isingSpin (σ j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ * (_ * (ProbabilityTheory.isingSpin (σ j) / √(n : ℝ))) = _; field_simp [hsqrt_ne]
  rw [hD, Real.exp_sum, finset_prod_rpow Finset.univ _ (fun _ _ ↦ (Real.exp_pos _).le)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [← Real.exp_mul]; congr 1; ring

private lemma discreteZBin_hypercube {d n : ℕ} (hn : 0 < n) (e : Fin (2 ^ n) ≃ (Fin n → Bool))
    (c_seq : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ) {βBar s : ℝ} (hs : s = 1 ∨ s = -1) :
    discreteZBin (hopfieldHypercubeVec n ∘ e) c_seq h (βBar * √(n : ℝ)) s =
      ∏ j : Fin n, (2 * Real.cosh (βBar * ∑ k : Fin (d + 1), c_seq k * h k j)) := by
  rw [discreteZBin_def, ← e.symm.sum_comp]
  simp_rw [discreteCBin_rpow_hypercube hn e c_seq h βBar s]
  rw [← Fintype.prod_sum (fun j b ↦
    Real.exp (s * (βBar * ∑ k : Fin (d + 1), c_seq k * h k j) * ProbabilityTheory.isingSpin b))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sum_bool_exp_isingSpin]; rcases hs with rfl | rfl <;> simp

private lemma sum_discreteGamma0Bin_hypercube {d n : ℕ} (hn : 0 < n)
    (e : Fin (2 ^ n) ≃ (Fin n → Bool)) (c_seq : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ)
    {βBar s : ℝ} (hs : s = 1 ∨ s = -1) (j₀ : Fin n) :
    ∑ i₁ : Fin (2 ^ n), discreteGamma0Bin (hopfieldHypercubeVec n ∘ e) c_seq h
        (βBar * √(n : ℝ)) s i₁ * ProbabilityTheory.isingSpin (e i₁ j₀) =
      s * Real.tanh (βBar * ∑ k : Fin (d + 1), c_seq k * h k j₀) := by
  let hc (j : Fin n) : ℝ := ∑ k : Fin (d + 1), c_seq k * h k j
  let f (j : Fin n) (b : Bool) : ℝ := Real.exp (s * (βBar * hc j) * ProbabilityTheory.isingSpin b)
  let g (j : Fin n) (b : Bool) : ℝ :=
    if j = j₀ then f j b * ProbabilityTheory.isingSpin b else f j b
  have hterm (σ : Fin n → Bool) :
      (discreteCBin (hopfieldHypercubeVec n ∘ e) c_seq h (βBar * √(n : ℝ)) (e.symm σ)) ^ s *
        ProbabilityTheory.isingSpin (σ j₀) = ∏ j : Fin n, g j (σ j) := by
    rw [discreteCBin_rpow_hypercube hn e c_seq h βBar s]
    have hl := Finset.mul_prod_erase Finset.univ (fun j ↦ f j (σ j)) (Finset.mem_univ j₀)
    have hr := Finset.mul_prod_erase Finset.univ (fun j ↦ g j (σ j)) (Finset.mem_univ j₀)
    have her : ∏ j ∈ Finset.univ.erase j₀, g j (σ j) =
        ∏ j ∈ Finset.univ.erase j₀, f j (σ j) :=
      Finset.prod_congr rfl fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
    have hg0 : g j₀ (σ j₀) = f j₀ (σ j₀) * ProbabilityTheory.isingSpin (σ j₀) := by
      simp only [g, ite_true]
    rw [hg0, her] at hr; rw [← hl, mul_right_comm, hr]
  simp_rw [discreteGamma0Bin_def, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [← e.symm.sum_comp]; simp_rw [Equiv.apply_symm_apply, hterm]; rw [← Fintype.prod_sum g]
  have hcosh_eq (j : Fin n) : ∑ b : Bool, f j b = 2 * Real.cosh (βBar * hc j) := by
    dsimp only [f]; rw [sum_bool_exp_isingSpin]; rcases hs with rfl | rfl <;> simp
  have hsinh_eq : ∑ b : Bool, f j₀ b * ProbabilityTheory.isingSpin b =
      2 * (s * Real.sinh (βBar * hc j₀)) := by
    dsimp only [f]; rw [sum_bool_exp_isingSpin_mul]
    rcases hs with rfl | rfl <;> simp [Real.sinh_neg]
  have hnum_prod : (∏ j : Fin n, ∑ b : Bool, g j b) =
      (s * Real.tanh (βBar * hc j₀)) * ∏ j : Fin n, (2 * Real.cosh (βBar * hc j)) := by
    have hl := Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ b : Bool, g j b) (Finset.mem_univ j₀)
    have hr := Finset.mul_prod_erase Finset.univ (fun j ↦ 2 * Real.cosh (βBar * hc j))
      (Finset.mem_univ j₀)
    have her : ∏ j ∈ Finset.univ.erase j₀, ∑ b : Bool, g j b =
        ∏ j ∈ Finset.univ.erase j₀, (2 * Real.cosh (βBar * hc j)) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp only [g, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
        exact hcosh_eq j
    have hg0 : ∑ b : Bool, g j₀ b = 2 * (s * Real.sinh (βBar * hc j₀)) := by
      simp only [g, ite_true]; exact hsinh_eq
    rw [← hl, hg0, her, ← hr, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos _).ne']
  rw [hnum_prod, discreteZBin_hypercube hn e c_seq h hs]
  exact mul_div_cancel_right₀ _
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero two_ne_zero (Real.cosh_pos _).ne')

private lemma continuous_tanh : Continuous Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma measurable_tanh_mul (βBar : ℝ) : Measurable (fun y : ℝ ↦ Real.tanh (βBar * y)) :=
  (continuous_tanh.comp (continuous_const.mul continuous_id)).measurable

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  have hcosh := Real.cosh_pos x
  rw [Real.tanh_eq_sinh_div_cosh]
  have h1 : Real.sinh x ≤ Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-x)]
  have h2 : -Real.cosh x ≤ Real.sinh x := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos x]
  exact abs_le.mpr ⟨(le_div_iff₀ hcosh).mpr (by linarith), (div_le_one hcosh).mpr h1⟩

private lemma finiteBetaZetaBin_bounds :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      {βBar : ℝ} (_ : 0 < βBar),
      Measurable (finiteBetaZetaBin βBar d q c) ∧
      ∀ h : ℝ, zetaBinSeq d q c h ≤ finiteBetaZetaBin βBar d q c h ∧
        finiteBetaZetaBin βBar d q c h ≤ 2 ^ (c (Fin.last d).castSucc / βBar) * zetaBinSeq d q c h
  | 0, q, c, hc0, _, βBar, hβBar => by
      have hfn : finiteBetaZetaBin βBar 0 q c = fun h ↦ (2 * Real.cosh (βBar * h)) ^ (c 0 / βBar) :=
        rfl
      have hcont : Continuous (finiteBetaZetaBin βBar 0 q c) := by
        rw [hfn]
        exact ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).const_mul 2).rpow
          continuous_const fun _ ↦ Or.inl (mul_pos two_pos (Real.cosh_pos _)).ne'
      refine ⟨hcont.measurable, fun h ↦ ?_⟩
      rw [zetaBinSeq_zero, finiteBetaZetaBin_zero]
      have h2c : Real.exp (βBar * |h|) ≤ 2 * Real.cosh (βBar * h) ∧
          2 * Real.cosh (βBar * h) ≤ 2 * Real.exp (βBar * |h|) := by
        rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
        refine ⟨?_, ?_⟩
        · rcases le_total 0 h with hh | hh
          · rw [abs_of_nonneg hh]; linarith [Real.exp_pos (-(βBar * h))]
          · rw [abs_of_nonpos hh, mul_neg]; linarith [Real.exp_pos (βBar * h)]
        · have h1 : βBar * h ≤ βBar * |h| := mul_le_mul_of_nonneg_left (le_abs_self h) hβBar.le
          have h2 : -(βBar * h) ≤ βBar * |h| := by
            rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs h) hβBar.le
          linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
      refine ⟨?_, ?_⟩
      · calc Real.exp (c 0 * |h|) = (Real.exp (βBar * |h|)) ^ (c 0 / βBar) := by
              rw [← Real.exp_mul]; congr 1; field_simp [hβBar.ne']
          _ ≤ (2 * Real.cosh (βBar * h)) ^ (c 0 / βBar) :=
              Real.rpow_le_rpow (Real.exp_pos _).le h2c.1 (div_pos hc0 hβBar).le
      · calc (2 * Real.cosh (βBar * h)) ^ (c 0 / βBar)
            ≤ (2 * Real.exp (βBar * |h|)) ^ (c 0 / βBar) :=
              Real.rpow_le_rpow (mul_pos two_pos (Real.cosh_pos _)).le h2c.2 (div_pos hc0 hβBar).le
          _ = 2 ^ (c 0 / βBar) * Real.exp (c 0 * |h|) := by
              rw [Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul]
              congr 2; field_simp [hβBar.ne']
  | d + 1, q, c, hc0, hc_in, βBar, hβBar => by
      let q' (i : Fin (d + 2)) := q i.castSucc; let c' (i : Fin (d + 2)) := c i.castSucc
      obtain ⟨hm', hbd'⟩ := finiteBetaZetaBin_bounds d q' c' hc0 (fun k ↦ hc_in k.castSucc) hβBar
      have hc_in_pos : 0 < c (Fin.last d).castSucc.castSucc := by
        cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
      set m : ℝ := c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc
      have hm_pos : 0 < m := div_pos (hc_in (Fin.last d)) hc_in_pos
      refine ⟨((hm'.comp (measurable_fst.add (measurable_const.mul measurable_snd))).pow_const
        m).stronglyMeasurable.integral_prod_right.measurable, fun h ↦ ?_⟩
      have hzp := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
      have hstep (z : ℝ) :
          (zetaBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^ m ≤
            (finiteBetaZetaBin βBar d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^ m ∧
          (finiteBetaZetaBin βBar d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^ m ≤
            2 ^ (c (Fin.last (d + 1)).castSucc / βBar) *
              (zetaBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^ m := by
        have hz := hbd' (h + sflCk q (Fin.last d).castSucc * z)
        refine ⟨Real.rpow_le_rpow (hzp _).le hz.1 hm_pos.le, ?_⟩
        calc (finiteBetaZetaBin βBar d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^ m
            ≤ (2 ^ (c' (Fin.last d).castSucc / βBar) *
                zetaBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^ m :=
              Real.rpow_le_rpow (le_trans (hzp _).le hz.1) hz.2 hm_pos.le
          _ = 2 ^ (c (Fin.last (d + 1)).castSucc / βBar) *
                (zetaBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^ m := by
              rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (hzp _).le,
                ← Real.rpow_mul zero_le_two]
              congr 2; dsimp only [c', m]; field_simp [hc_in_pos.ne']; rfl
      have hint_z := zetaBinSeq_step_integrable q c hc0 hc_in h
      have hint_fb : Integrable (fun z : ℝ ↦
          (finiteBetaZetaBin βBar d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^ m)
          (gaussianReal 0 1) := by
        refine (hint_z.const_mul (2 ^ (c (Fin.last (d + 1)).castSucc / βBar))).mono'
          (((hm'.comp (continuous_const.add
            (continuous_const.mul continuous_id)).measurable).pow_const m).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_trans (hzp _).le (hbd' _).1) m)]
        exact (hstep z).2
      rw [zetaBinSeq_succ, finiteBetaZetaBin_succ]
      exact ⟨integral_mono hint_z hint_fb fun z ↦ (hstep z).1,
        (integral_mono hint_fb (hint_z.const_mul _) fun z ↦ (hstep z).2).trans_eq
          (integral_const_mul _ _)⟩

private lemma finiteBetaZetaBin_pos {d : ℕ} (q c : Fin (d + 2) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) {βBar : ℝ} (hβBar : 0 < βBar) (h : ℝ) :
    0 < finiteBetaZetaBin βBar d q c h :=
  lt_of_lt_of_le ((zetaBinSeq_pos_cont_bound d q c hc0 hc_in).2.1 h)
    ((finiteBetaZetaBin_bounds d q c hc0 hc_in hβBar).2 h).1

private lemma finiteBetaZetaBin_rpow_le {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) {βBar : ℝ} (hβBar : 0 < βBar) (x : ℝ) :
    (finiteBetaZetaBin βBar d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) x) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) ≤
      2 ^ (c (Fin.last (d + 1)).castSucc / βBar) *
        (zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) x) ^
          (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) := by
  let q' (i : Fin (d + 2)) := q i.castSucc; let c' (i : Fin (d + 2)) := c i.castSucc
  have hc_in_pos : 0 < c (Fin.last d).castSucc.castSucc := by
    cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
  have hzp := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1 x
  have hbd := (finiteBetaZetaBin_bounds d q' c' hc0 (fun k ↦ hc_in k.castSucc) hβBar).2 x
  set m := c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc
  calc (finiteBetaZetaBin βBar d q' c' x) ^ m
      ≤ (2 ^ (c' (Fin.last d).castSucc / βBar) * zetaBinSeq d q' c' x) ^ m :=
        Real.rpow_le_rpow (le_trans hzp.le hbd.1) hbd.2
          (div_pos (hc_in (Fin.last d)) hc_in_pos).le
    _ = 2 ^ (c (Fin.last (d + 1)).castSucc / βBar) * (zetaBinSeq d q' c' x) ^ m := by
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hzp.le, ← Real.rpow_mul zero_le_two]
        congr 2; dsimp only [c', m]; field_simp [hc_in_pos.ne']; rfl

private lemma finiteBetaZetaBin_step_integrable {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) {βBar : ℝ} (hβBar : 0 < βBar) (h : ℝ) :
    Integrable (fun z : ℝ ↦ (finiteBetaZetaBin βBar d (fun i ↦ q i.castSucc)
        (fun i ↦ c i.castSucc) (h + sflCk q (Fin.last d).castSucc * z)) ^
      (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc))
      (gaussianReal 0 1) := by
  have hm' := (finiteBetaZetaBin_bounds d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
    hc0 (fun k ↦ hc_in k.castSucc) hβBar).1
  refine ((zetaBinSeq_step_integrable q c hc0 hc_in h).const_mul
    (2 ^ (c (Fin.last (d + 1)).castSucc / βBar))).mono'
    (((hm'.comp (continuous_const.add
      (continuous_const.mul continuous_id)).measurable).pow_const _).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
    (finiteBetaZetaBin_pos (d := d) _ _ hc0 (fun k ↦ hc_in k.castSucc) hβBar _).le _)]
  exact finiteBetaZetaBin_rpow_le q c hc0 hc_in hβBar _

private lemma finiteBeta_step_meas_bounds {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) {βBar : ℝ} (hβBar : 0 < βBar)
    {g : ℝ → ℝ} (hgm : Measurable g) {lo hi : ℝ} (hbd : ∀ x, lo ≤ g x ∧ g x ≤ hi) :
    let F : ℝ → ℝ := fun h ↦ ∫ z : ℝ,
      ((finiteBetaZetaBin βBar d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        finiteBetaZetaBin βBar (d + 1) q c h) * g (h + sflCk q (Fin.last d).castSucc * z)
      ∂(gaussianReal 0 1)
    Measurable F ∧ ∀ h, lo ≤ F h ∧ F h ≤ hi := by
  let q' (i : Fin (d + 2)) := q i.castSucc; let c' (i : Fin (d + 2)) := c i.castSucc
  have hm' := (finiteBetaZetaBin_bounds d q' c' hc0 (fun k ↦ hc_in k.castSucc) hβBar).1
  have hZm := (finiteBetaZetaBin_bounds (d + 1) q c hc0 hc_in hβBar).1
  set m := c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc
  set a := sflCk q (Fin.last d).castSucc
  let w (h z : ℝ) :=
    (finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m / finiteBetaZetaBin βBar (d + 1) q c h
  have haff : Measurable (fun p : ℝ × ℝ ↦ p.1 + a * p.2) :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  have hw_meas : Measurable (Function.uncurry w) :=
    ((hm'.comp haff).pow_const m).div (hZm.comp measurable_fst)
  refine ⟨(hw_meas.mul (hgm.comp haff)).stronglyMeasurable.integral_prod_right.measurable,
    fun h ↦ ?_⟩
  have hw_nn z : 0 ≤ w h z := div_nonneg
    (Real.rpow_nonneg (finiteBetaZetaBin_pos q' c' hc0 (fun k ↦ hc_in k.castSucc) hβBar _).le _)
    (finiteBetaZetaBin_pos q c hc0 hc_in hβBar h).le
  have hw_int : Integrable (w h) (gaussianReal 0 1) :=
    (finiteBetaZetaBin_step_integrable q c hc0 hc_in hβBar h).div_const _
  have hw_sum : ∫ z : ℝ, w h z ∂(gaussianReal 0 1) = 1 := by
    simp only [w, integral_div]
    rw [← finiteBetaZetaBin_succ βBar d q c h,
      div_self (finiteBetaZetaBin_pos q c hc0 hc_in hβBar h).ne']
  have hint : Integrable (fun z ↦ w h z * g (h + a * z)) (gaussianReal 0 1) := by
    refine (hw_int.const_mul (max |lo| |hi|)).mono'
      (((hw_meas.comp (measurable_const.prodMk measurable_id)).mul (hgm.comp
        (continuous_const.add
          (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    have hab : |g (h + a * z)| ≤ max |lo| |hi| := abs_le.mpr
      ⟨by linarith [(hbd (h + a * z)).1, neg_abs_le lo, le_max_left |lo| |hi|],
       by linarith [(hbd (h + a * z)).2, le_abs_self hi, le_max_right |lo| |hi|]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn z), mul_comm (max |lo| |hi|)]
    exact mul_le_mul_of_nonneg_left hab (hw_nn z)
  refine ⟨?_, ?_⟩
  · calc lo = ∫ z : ℝ, lo * w h z ∂(gaussianReal 0 1) := by rw [integral_const_mul, hw_sum, mul_one]
      _ ≤ ∫ z : ℝ, w h z * g (h + a * z) ∂(gaussianReal 0 1) :=
          integral_mono (hw_int.const_mul lo) hint fun z ↦ by
            rw [mul_comm lo]; exact mul_le_mul_of_nonneg_left (hbd _).1 (hw_nn z)
  · calc ∫ z : ℝ, w h z * g (h + a * z) ∂(gaussianReal 0 1)
        ≤ ∫ z : ℝ, hi * w h z ∂(gaussianReal 0 1) :=
          integral_mono hint (hw_int.const_mul hi) fun z ↦ by
            rw [mul_comm hi]; exact mul_le_mul_of_nonneg_left (hbd _).2 (hw_nn z)
      _ = hi := by rw [integral_const_mul, hw_sum, mul_one]

private lemma finiteBetaPhiOpBin_meas_bounds :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      {βBar : ℝ} (_ : 0 < βBar) {F : ℝ → ℝ} (_ : Measurable F) {lo hi : ℝ}
      (_ : ∀ x, lo ≤ F x ∧ F x ≤ hi),
      Measurable (fun h ↦ finiteBetaPhiOpBin βBar d q c h F) ∧
        ∀ h, lo ≤ finiteBetaPhiOpBin βBar d q c h F ∧ finiteBetaPhiOpBin βBar d q c h F ≤ hi
  | 0, _, _, _, _, _, _, _, hFm, _, _, hbd => ⟨hFm, hbd⟩
  | d + 1, q, c, hc0, hc_in, βBar, hβBar, F, hFm, lo, hi, hbd => by
      obtain ⟨hgm, hg_bd⟩ := finiteBetaPhiOpBin_meas_bounds d (fun i ↦ q i.castSucc)
        (fun i ↦ c i.castSucc) hc0 (fun k ↦ hc_in k.castSucc) hβBar hFm hbd
      simpa only [← finiteBetaPhiOpBin_succ] using
        finiteBeta_step_meas_bounds q c hc0 hc_in hβBar hgm hg_bd

private lemma finiteBetaOvlpPKernel_meas_bounds :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      {βBar : ℝ} (_ : 0 < βBar) (j : Fin d),
      Measurable (finiteBetaOvlpPKernel βBar q c j) ∧
        ∀ h, 0 ≤ finiteBetaOvlpPKernel βBar q c j h ∧ finiteBetaOvlpPKernel βBar q c j h ≤ 1
  | 0, _, _, _, _, _, _, j => Fin.elim0 j
  | d + 1, q, c, hc0, hc_in, βBar, hβBar, j => by
      refine Fin.lastCases ?_ (fun i : Fin d ↦ ?_) j
      · have hfn : finiteBetaOvlpPKernel βBar q c (Fin.last d) = fun h ↦
            (finiteBetaPhiOpBin βBar (d + 1) q c h (fun y ↦ Real.tanh (βBar * y))) ^ 2 :=
          funext fun h ↦ by rw [finiteBetaOvlpPKernel, Fin.lastCases_last]
        obtain ⟨hm, hbd⟩ := finiteBetaPhiOpBin_meas_bounds (d + 1) q c hc0 hc_in hβBar
          (measurable_tanh_mul βBar) (fun y ↦ abs_le.mp (abs_tanh_le_one _))
        rw [hfn]; refine ⟨hm.pow_const 2, fun h ↦ ⟨sq_nonneg _, ?_⟩⟩
        dsimp only; rw [← sq_abs]
        have hab := abs_le.mpr (hbd h)
        nlinarith [abs_nonneg
          (finiteBetaPhiOpBin βBar (d + 1) q c h (fun y ↦ Real.tanh (βBar * y)))]
      · obtain ⟨hkm, hk_bd⟩ := finiteBetaOvlpPKernel_meas_bounds d (fun k ↦ q k.castSucc)
          (fun k ↦ c k.castSucc) hc0 (fun k ↦ hc_in k.castSucc) hβBar i
        obtain ⟨hm, hbd⟩ := finiteBeta_step_meas_bounds q c hc0 hc_in hβBar hkm hk_bd
        have hpt (h : ℝ) : finiteBetaOvlpPKernel βBar q c i.castSucc h = ∫ z : ℝ,
            ((finiteBetaZetaBin βBar d (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc)
                (h + sflCk q (Fin.last d).castSucc * z)) ^
              (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
              finiteBetaZetaBin βBar (d + 1) q c h) *
              finiteBetaOvlpPKernel βBar (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc) i
                (h + sflCk q (Fin.last d).castSucc * z) ∂(gaussianReal 0 1) := by
          rw [finiteBetaOvlpPKernel, Fin.lastCases_castSucc]
        exact ⟨by rw [show finiteBetaOvlpPKernel βBar q c i.castSucc = _ from funext hpt]; exact hm,
          fun h ↦ by rw [hpt h]; exact hbd h⟩

private lemma finiteBetaOvlpPFormula_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (q₁ : Fin (d₁ + 2) → ℝ) (q₂ : Fin (d₂ + 2) → ℝ)
    (c₁ : Fin (d₁ + 2) → ℝ) (c₂ : Fin (d₂ + 2) → ℝ) (βBar : ℝ) (j₁ : Fin d₁) (j₂ : Fin d₂)
    (hq : ∀ i, q₁ i = q₂ (Fin.cast (by omega) i))
    (hc : ∀ i, c₁ i = c₂ (Fin.cast (by omega) i)) (hj : j₁.1 = j₂.1) :
    finiteBetaOvlpPFormula d₁ q₁ c₁ βBar j₁ = finiteBetaOvlpPFormula d₂ q₂ c₂ βBar j₂ := by
  subst hd
  have hq' : q₁ = q₂ := funext fun i ↦ by simpa using hq i
  have hc' : c₁ = c₂ := funext fun i ↦ by simpa using hc i
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hq' hc' hj'; rfl

private lemma discrete_hypercube_in_eq_finiteBeta :
    ∀ (k : ℕ) (q c : Fin (k + 3) → ℝ) (_ : 0 < c 0)
      (_ : ∀ l : Fin (k + 1), 0 < c l.castSucc.succ) {βBar : ℝ} (_ : 0 < βBar) (h : ℝ),
      let m_in : Fin (k + 2) → ℝ := fun l ↦ if l.1 = 0 then 1 else c l.castSucc / βBar
      let Z : (Fin (k + 1) → ℝ) → ℝ := fun v ↦
        2 * Real.cosh (βBar * (h + ∑ l : Fin (k + 1), sflCk q l.castSucc * v l))
      DiscreteZetaIntegrable (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) m_in Z ∧
      discreteZetaSeq (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) m_in Z =
        finiteBetaZetaBin βBar (k + 1) q c h ∧
      ∀ F : ℝ → ℝ, discretePhiOpIter (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) m_in Z
          (fun v ↦ F (h + ∑ l : Fin (k + 1), sflCk q l.castSucc * v l)) =
        finiteBetaPhiOpBin βBar (k + 1) q c h F
  | 0, q, c, hc0, hc_in, βBar, hβBar, h => by
      dsimp only
      have hm_ratio : (if (Fin.last 1 : Fin 2).1 = 0 then (1 : ℝ)
            else c (Fin.last 1).castSucc / βBar) /
          (if (Fin.last 0 : Fin 1).castSucc.1 = 0 then 1
            else c (Fin.last 0).castSucc.castSucc / βBar) = c 1 / βBar := by simp
      have harg0 (v : ℝ) : h + ∑ l : Fin 1,
          sflCk q l.castSucc * Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 v l =
          h + sflCk q (Fin.last 0).castSucc * v := by
        rw [Fin.sum_univ_one, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
      have hrew (v : ℝ) :
          (2 * Real.cosh (βBar * (h + sflCk q (Fin.last 0).castSucc * v))) ^ (c 1 / βBar) =
          (finiteBetaZetaBin βBar 0 (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
            (h + sflCk q (Fin.last 0).castSucc * v)) ^
            (c (Fin.last 0).succ.castSucc / c (Fin.last 0).castSucc.castSucc) := by
        rw [finiteBetaZetaBin_zero, ← Real.rpow_mul (mul_pos two_pos (Real.cosh_pos _)).le,
          show (Fin.last 0 : Fin 1).succ.castSucc = 1 from rfl,
          show (Fin.last 0 : Fin 1).castSucc.castSucc = 0 from rfl, Fin.castSucc_zero]
        congr 2; field_simp [hc0.ne']
      have hint : Integrable (fun v : ℝ ↦
          (2 * Real.cosh (βBar * (h + ∑ l : Fin 1,
            sflCk q l.castSucc * Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 v l))) ^
            ((if (Fin.last 1 : Fin 2).1 = 0 then 1 else c (Fin.last 1).castSucc / βBar) /
              if (Fin.last 0 : Fin 1).castSucc.1 = 0 then 1
              else c (Fin.last 0).castSucc.castSucc / βBar)) (gaussianReal 0 1) := by
        simp_rw [hm_ratio, harg0, hrew]
        exact finiteBetaZetaBin_step_integrable q c hc0 hc_in hβBar h
      have hZeq : discreteZetaSeq (fun _ : Fin 1 ↦ gaussianReal 0 1)
          (fun l ↦ if l.1 = 0 then 1 else c l.castSucc / βBar)
          (fun v ↦ 2 * Real.cosh (βBar * (h + ∑ l : Fin 1, sflCk q l.castSucc * v l))) =
          finiteBetaZetaBin βBar 1 q c h := by
        rw [discreteZetaSeq_succ, finiteBetaZetaBin_succ]
        simp_rw [discreteZetaSeq_zero, hm_ratio, harg0, hrew]
      refine ⟨⟨fun _ ↦ trivial, hint⟩, hZeq, fun F ↦ ?_⟩
      rw [discretePhiOpIter_succ, discretePhiOp_def, finiteBetaPhiOpBin_succ, hZeq]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      simp only [discreteZetaSeq_zero, discretePhiOpIter_zero, finiteBetaPhiOpBin_zero,
        hm_ratio, harg0, hrew]
  | k + 1, q, c, hc0, hc_in, βBar, hβBar, h => by
      dsimp only
      have hm_ratio :
          (if (Fin.last (k + 2) : Fin (k + 3)).1 = 0 then (1 : ℝ)
            else c (Fin.last (k + 2)).castSucc / βBar) /
          (if (Fin.last (k + 1) : Fin (k + 2)).castSucc.1 = 0 then 1
            else c (Fin.last (k + 1)).castSucc.castSucc / βBar) =
          c (Fin.last (k + 1)).succ.castSucc / c (Fin.last (k + 1)).castSucc.castSucc := by
        simp only [Fin.val_last, Fin.val_castSucc, add_eq_zero, one_ne_zero, and_false,
          OfNat.ofNat_ne_zero, ↓reduceIte]
        rw [show (Fin.last (k + 2)).castSucc = (Fin.last (k + 1)).succ.castSucc from
          Fin.ext (by simp)]
        field_simp [hβBar.ne']
      have harg (v : ℝ) (w : Fin (k + 1) → ℝ) :
          h + ∑ l : Fin (k + 2), sflCk q l.castSucc * Fin.snoc (α := fun _ ↦ ℝ) w v l =
            (h + sflCk q (Fin.last (k + 1)).castSucc * v) +
              ∑ l : Fin (k + 1), sflCk (fun i ↦ q i.castSucc) l.castSucc * w l := by
        rw [Fin.sum_univ_castSucc]; simp [ProbabilityTheory.sflRdtC_def]; ring
      have hm_shift : (fun i : Fin (k + 2) ↦
          if i.castSucc.1 = 0 then (1 : ℝ) else c i.castSucc.castSucc / βBar) =
          fun i ↦ if i.1 = 0 then 1 else (fun j ↦ c j.castSucc) i.castSucc / βBar := rfl
      have ih (v : ℝ) := discrete_hypercube_in_eq_finiteBeta k (fun i ↦ q i.castSucc)
        (fun i ↦ c i.castSucc) hc0 (fun l ↦ hc_in l.castSucc) hβBar
        (h + sflCk q (Fin.last (k + 1)).castSucc * v)
      have hinner_Z (v : ℝ) :
          discreteZetaSeq (fun _ : Fin (k + 1) ↦ gaussianReal 0 1)
            (fun l ↦ if l.1 = 0 then 1 else (fun j ↦ c j.castSucc) l.castSucc / βBar)
            (fun w ↦ 2 * Real.cosh (βBar * (h + ∑ l : Fin (k + 2),
              sflCk q l.castSucc * Fin.snoc (α := fun _ ↦ ℝ) w v l))) =
          finiteBetaZetaBin βBar (k + 1) (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
            (h + sflCk q (Fin.last (k + 1)).castSucc * v) := by
        simp_rw [harg v]; exact (ih v).2.1
      have hZeq : discreteZetaSeq (fun _ : Fin (k + 2) ↦ gaussianReal 0 1)
          (fun l ↦ if l.1 = 0 then 1 else c l.castSucc / βBar)
          (fun v ↦ 2 * Real.cosh (βBar * (h + ∑ l : Fin (k + 2), sflCk q l.castSucc * v l))) =
          finiteBetaZetaBin βBar (k + 2) q c h := by
        rw [discreteZetaSeq_succ, finiteBetaZetaBin_succ βBar (k + 1) q c h]
        simp_rw [hm_ratio, hm_shift, hinner_Z]
      refine ⟨⟨fun v ↦ ?_, ?_⟩, hZeq, fun F ↦ ?_⟩
      · rw [hm_shift]; simpa only [harg v] using (ih v).1
      · simp_rw [hm_ratio, hm_shift, hinner_Z]
        exact finiteBetaZetaBin_step_integrable q c hc0 hc_in hβBar h
      · rw [discretePhiOpIter_succ, discretePhiOp_def, finiteBetaPhiOpBin_succ βBar (k + 1) q c h,
          hZeq]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        simp_rw [hm_ratio, hm_shift, hinner_Z, harg v, (ih v).2.2 F]

private lemma discrete_hypercube_out_eq_finiteBeta :
    ∀ (r_out k : ℕ) (q c : Fin (k + 1 + r_out + 2) → ℝ) (_ : 0 < c 0)
      (_ : ∀ l : Fin (k + 1 + r_out), 0 < c l.castSucc.succ) {βBar : ℝ} (_ : 0 < βBar) (h : ℝ),
      let q_in : Fin (k + 3) → ℝ := fun i ↦ q ⟨i.1, by omega⟩
      let c_in : Fin (k + 3) → ℝ := fun i ↦ c ⟨i.1, by omega⟩
      let m_out : Fin (r_out + 1) → ℝ := fun i ↦ c ⟨k + 1 + i.1, by omega⟩ / βBar
      let Z_out : (Fin r_out → ℝ) → ℝ := fun v_out ↦
        finiteBetaZetaBin βBar (k + 1) q_in c_in
          (h + ∑ l : Fin r_out, sflCk q ⟨k + 1 + l.1, by omega⟩ * v_out l)
      let G_out : (Fin r_out → ℝ) → ℝ := fun v_out ↦
        (finiteBetaPhiOpBin βBar (k + 1) q_in c_in
          (h + ∑ l : Fin r_out, sflCk q ⟨k + 1 + l.1, by omega⟩ * v_out l)
          (fun y ↦ Real.tanh (βBar * y))) ^ 2
      DiscreteZetaIntegrable (fun _ : Fin r_out ↦ gaussianReal 0 1) m_out Z_out ∧
      discreteZetaSeq (fun _ : Fin r_out ↦ gaussianReal 0 1) m_out Z_out =
        finiteBetaZetaBin βBar (k + 1 + r_out) q c h ∧
      discretePhiOpIter (fun _ : Fin r_out ↦ gaussianReal 0 1) m_out Z_out G_out =
        finiteBetaOvlpPKernel βBar q c ⟨k, by omega⟩ h
  | 0, k, q, c, _, _, βBar, _, h => by
      dsimp only
      have hq_eq : (fun i : Fin (k + 3) ↦ q ⟨i.1, by omega⟩) = q :=
        funext fun i ↦ congrArg q (Fin.ext rfl)
      have hc_eq : (fun i : Fin (k + 3) ↦ c ⟨i.1, by omega⟩) = c :=
        funext fun i ↦ congrArg c (Fin.ext rfl)
      refine ⟨trivial, ?_, ?_⟩
      · rw [discreteZetaSeq_zero, Fin.sum_univ_zero, add_zero h]
      · rw [discretePhiOpIter_zero, Fin.sum_univ_zero, add_zero h,
          show (⟨k, by omega⟩ : Fin (k + 1 + 0)) = Fin.last k from Fin.ext rfl,
          finiteBetaOvlpPKernel, Fin.lastCases_last]
  | r + 1, k, q, c, hc0, hc_in, βBar, hβBar, h => by
      dsimp only
      let q' : Fin (k + 1 + r + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (k + 1 + r + 2) → ℝ := fun i ↦ c i.castSucc
      have hci : (⟨k + 1 + (Fin.last (r + 1)).1, by omega⟩ : Fin (k + 1 + (r + 1) + 2)) =
          (Fin.last (k + 1 + r)).succ.castSucc := Fin.ext (by simp; omega)
      have hci' : (⟨k + 1 + (Fin.last r).castSucc.1, by omega⟩ : Fin (k + 1 + (r + 1) + 2)) =
          (Fin.last (k + 1 + r)).castSucc.castSucc := Fin.ext (by simp)
      have hm_ratio : (c ⟨k + 1 + (Fin.last (r + 1)).1, by omega⟩ / βBar) /
          (c ⟨k + 1 + (Fin.last r).castSucc.1, by omega⟩ / βBar) =
          c (Fin.last (k + 1 + r)).succ.castSucc / c (Fin.last (k + 1 + r)).castSucc.castSucc := by
        rw [hci, hci']; field_simp [hβBar.ne']
      have harg (v : ℝ) (w : Fin r → ℝ) :
          h + ∑ l : Fin (r + 1), sflCk q ⟨k + 1 + l.1, by omega⟩ *
            Fin.snoc (α := fun _ ↦ ℝ) w v l =
            (h + sflCk q (Fin.last (k + 1 + r)).castSucc * v) +
              ∑ l : Fin r, sflCk q' ⟨k + 1 + l.1, by omega⟩ * w l := by
        rw [Fin.sum_univ_castSucc, ← add_assoc, add_right_comm h _ _]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have h1 : sflCk q ⟨k + 1 + (Fin.last r).1, by omega⟩ =
            sflCk q (Fin.last (k + 1 + r)).castSucc := by
          simp only [ProbabilityTheory.sflRdtC_def]
          congr 2
        rw [h1]; congr 2
      have hq_in_eq : (fun i : Fin (k + 3) ↦ q' ⟨i.1, by omega⟩) =
          fun i ↦ q ⟨i.1, by omega⟩ := rfl
      have hc_in_eq : (fun i : Fin (k + 3) ↦ c' ⟨i.1, by omega⟩) =
          fun i ↦ c ⟨i.1, by omega⟩ := rfl
      have hm_shift : (fun i : Fin (r + 1) ↦ c ⟨k + 1 + i.castSucc.1, by omega⟩ / βBar) =
          fun i ↦ c' ⟨k + 1 + i.1, by omega⟩ / βBar := rfl
      have ih (v : ℝ) := discrete_hypercube_out_eq_finiteBeta r k q' c' hc0
        (fun l ↦ hc_in l.castSucc) hβBar (h + sflCk q (Fin.last (k + 1 + r)).castSucc * v)
      have hinner_Z (v : ℝ) :
          discreteZetaSeq (fun _ : Fin r ↦ gaussianReal 0 1)
            (fun i ↦ c' ⟨k + 1 + i.1, by omega⟩ / βBar)
            (fun w ↦ finiteBetaZetaBin βBar (k + 1) (fun i ↦ q ⟨i.1, by omega⟩)
              (fun i ↦ c ⟨i.1, by omega⟩)
              (h + ∑ l : Fin (r + 1), sflCk q ⟨k + 1 + l.1, by omega⟩ *
                Fin.snoc (α := fun _ ↦ ℝ) w v l)) =
          finiteBetaZetaBin βBar (k + 1 + r) q' c'
            (h + sflCk q (Fin.last (k + 1 + r)).castSucc * v) := by
        simp_rw [harg v]; exact (ih v).2.1
      have hZ_rhs : finiteBetaZetaBin βBar (k + 1 + (r + 1)) q c h =
          finiteBetaZetaBin βBar (k + 1 + r + 1) q c h := rfl
      have hZeq : discreteZetaSeq (fun _ : Fin (r + 1) ↦ gaussianReal 0 1)
          (fun i ↦ c ⟨k + 1 + i.1, by omega⟩ / βBar)
          (fun v_out ↦ finiteBetaZetaBin βBar (k + 1) (fun i ↦ q ⟨i.1, by omega⟩)
            (fun i ↦ c ⟨i.1, by omega⟩)
            (h + ∑ l : Fin (r + 1), sflCk q ⟨k + 1 + l.1, by omega⟩ * v_out l)) =
          finiteBetaZetaBin βBar (k + 1 + (r + 1)) q c h := by
        rw [discreteZetaSeq_succ, hZ_rhs, finiteBetaZetaBin_succ]
        simp_rw [hm_ratio, hm_shift, hinner_Z]; dsimp only [q', c']
      refine ⟨⟨fun v ↦ ?_, ?_⟩, hZeq, ?_⟩
      · rw [hm_shift, ← hq_in_eq, ← hc_in_eq]; simpa only [harg v] using (ih v).1
      · simp_rw [hm_ratio, hm_shift, hinner_Z]
        exact finiteBetaZetaBin_step_integrable q c hc0 hc_in hβBar h
      · rw [discretePhiOpIter_succ, discretePhiOp_def, hZeq,
          show (⟨k, by omega⟩ : Fin (k + 1 + (r + 1))) = (⟨k, by omega⟩ : Fin (k + 1 + r)).castSucc
            from rfl,
          finiteBetaOvlpPKernel, Fin.lastCases_castSucc]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        simp_rw [hm_ratio, hm_shift, hinner_Z, harg v, ← hq_in_eq, ← hc_in_eq, (ih v).2.2]
        dsimp only [q', c']; rfl

private lemma discreteOverlapXBin_hypercube_pt {k r_out n : ℕ} (hn : 0 < n)
    (e : Fin (2 ^ n) ≃ (Fin n → Bool)) (q_d c_d : Fin (k + 1 + r_out + 2) → ℝ)
    (hc0 : 0 < c_d 0) (hc_d_in : ∀ l : Fin (k + 1 + r_out), 0 < c_d l.castSucc.succ)
    {βBar s : ℝ} (hβBar : 0 < βBar) (hs : s = 1 ∨ s = -1) (h_out : Fin n → ℝ) :
    let k₁ : ℕ := k + 1
    let m_in : Fin (k₁ + 1) → ℝ := fun l ↦ if l.1 = 0 then 1 else c_d ⟨l.1, by omega⟩ / βBar
    let m_out : Fin (r_out + 1) → ℝ := fun i ↦ c_d ⟨k₁ + i.1, by omega⟩ / βBar
    let c_seq : Fin (k₁ + r_out + 1) → ℝ := fun l ↦ sflCk q_d (Fin.cast (by omega) l)
    let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    ∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n),
      discreteGammaKBin (fun _ ↦ μn) (fun _ ↦ μn) m_in m_out
        (hopfieldHypercubeVec n ∘ e) c_seq h_out (βBar * √(n : ℝ)) s i₁ p₁ *
        (∑ j₀ : Fin n, hopfieldHypercubeVec n (e i₁) j₀ * hopfieldHypercubeVec n (e p₁) j₀) =
      (n : ℝ)⁻¹ * ∑ j₀ : Fin n, finiteBetaOvlpPKernel βBar q_d c_d ⟨k, by omega⟩
        (sflCk q_d (Fin.last (k + 1 + r_out)) * h_out j₀) := by
  intro k₁ m_in m_out c_seq μn
  let μ1 : Measure ℝ := gaussianReal 0 1
  let q_in : Fin (k + 3) → ℝ := fun i ↦ q_d ⟨i.1, by omega⟩
  let c_in : Fin (k + 3) → ℝ := fun i ↦ c_d ⟨i.1, by omega⟩
  let h_base (v_out : Fin r_out → Fin n → ℝ) (j₀ : Fin n) : ℝ :=
    sflCk q_d (Fin.last (k + 1 + r_out)) * h_out j₀ +
      ∑ l : Fin r_out, sflCk q_d ⟨k + 1 + l.1, by omega⟩ * v_out l j₀
  let Z_j (v_out : Fin r_out → Fin n → ℝ) (j₀ : Fin n) (v_in_j : Fin (k + 1) → ℝ) : ℝ :=
    2 * Real.cosh (βBar * (h_base v_out j₀ + ∑ l : Fin (k + 1), sflCk q_in l.castSucc * v_in_j l))
  have hc_seq_last : c_seq (Fin.last (k₁ + r_out)) = sflCk q_d (Fin.last (k + 1 + r_out)) := by
    dsimp only [c_seq, ProbabilityTheory.sflRdtC_def]; congr 2
  have hc_seq_in (l : Fin k₁) : c_seq (Fin.castAdd r_out l).castSucc = sflCk q_in l.castSucc := by
    dsimp only [c_seq, q_in, ProbabilityTheory.sflRdtC_def]; congr 2
  have hc_seq_out (l : Fin r_out) :
      c_seq (Fin.natAdd k₁ l).castSucc = sflCk q_d ⟨k + 1 + l.1, by omega⟩ := by
    dsimp only [c_seq, ProbabilityTheory.sflRdtC_def]; congr 2
  let pack (v_out : Fin r_out → Fin n → ℝ) (v_in : Fin k₁ → Fin n → ℝ) :=
    Fin.snoc (α := fun _ ↦ Fin n → ℝ) (Fin.append v_in v_out) h_out
  let Z_full v_out v_in :=
    discreteZBin (hopfieldHypercubeVec n ∘ e) c_seq (pack v_out v_in) (βBar * √(n : ℝ)) s
  have hZ_split (v_out : Fin r_out → Fin n → ℝ) :
      Z_full v_out = fun v_in ↦ ∏ j₀ : Fin n, Z_j v_out j₀ (fun l ↦ v_in l j₀) :=
    funext fun v_in ↦ by
    dsimp only [Z_full]; rw [discreteZBin_hypercube hn e c_seq _ hs]
    refine Finset.prod_congr rfl fun j₀ _ ↦ ?_
    congr 2; rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
    simp only [pack, Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
    dsimp only [h_base]; simp_rw [hc_seq_last, hc_seq_in, hc_seq_out]; ring
  have hZ_j_pos v_out j₀ v_in_j : 0 < Z_j v_out j₀ v_in_j := mul_pos two_pos (Real.cosh_pos _)
  have hint_in_1d v_out j₀ := discrete_hypercube_in_eq_finiteBeta k q_in c_in hc0
    (fun l ↦ hc_d_in ⟨l.1, by omega⟩) hβBar (h_base v_out j₀)
  have hint_in_bin v_out : DiscreteZetaIntegrable (fun _ : Fin k₁ ↦ μn) m_in (Z_full v_out) := by
    rw [hZ_split v_out]
    exact discreteZetaIntegrable_pi_prod (fun _ ↦ μ1) m_in (Z_j v_out)
      (fun _ _ ↦ (hZ_j_pos _ _ _).le) (fun j₀ ↦ (hint_in_1d v_out j₀).1)
  have hint_out_1d j₀ := discrete_hypercube_out_eq_finiteBeta r_out k q_d c_d hc0 hc_d_in
    hβBar (sflCk q_d (Fin.last (k + 1 + r_out)) * h_out j₀)
  let Z_out v_out := discreteZetaSeq (fun _ : Fin k₁ ↦ μn) m_in (Z_full v_out)
  have hZ_out_prod : Z_out = fun v_out ↦
      ∏ j₀ : Fin n, finiteBetaZetaBin βBar (k + 1) q_in c_in (h_base v_out j₀) :=
    funext fun v_out ↦ by
      dsimp only [Z_out]; rw [hZ_split v_out,
        discreteZetaSeq_pi_prod (fun _ ↦ μ1) m_in (Z_j v_out) (fun _ _ ↦ (hZ_j_pos _ _ _).le)]
      exact Finset.prod_congr rfl fun j₀ _ ↦ (hint_in_1d v_out j₀).2.1
  have hint_out_bin : DiscreteZetaIntegrable (fun _ : Fin r_out ↦ μn) m_out Z_out := by
    rw [hZ_out_prod]
    exact discreteZetaIntegrable_pi_prod (fun _ ↦ μ1) m_out
      (fun j₀ w ↦ finiteBetaZetaBin βBar (k + 1) q_in c_in
        (sflCk q_d (Fin.last (k + 1 + r_out)) * h_out j₀ +
          ∑ l : Fin r_out, sflCk q_d ⟨k + 1 + l.1, by omega⟩ * w l))
      (fun _ _ ↦ (finiteBetaZetaBin_pos q_in c_in hc0
        (fun l ↦ hc_d_in ⟨l.1, by omega⟩) hβBar _).le)
      (fun j₀ ↦ (hint_out_1d j₀).1)
  let γ₀ (i₁ : Fin (2 ^ n)) v_out v_in :=
    discreteGamma0Bin (hopfieldHypercubeVec n ∘ e) c_seq (pack v_out v_in) (βBar * √(n : ℝ)) s i₁
  have hC_m := measurable_discreteCBin_rpow_pack (k₁ := k₁) (r_out := r_out) h_out
    (hopfieldHypercubeVec n ∘ e) c_seq (βBar * √(n : ℝ)) s
  have hZ_pack_m : Measurable (Function.uncurry Z_full) :=
    Finset.measurable_sum Finset.univ fun i₁ _ ↦ hC_m i₁
  have hZ_out_m : Measurable Z_out := measurable_discreteZetaSeq_param _ m_in hZ_pack_m
  have hZ_full_pos v_out v_in : 0 < Z_full v_out v_in :=
    discreteZBin_pos (pow_pos two_pos n) _ _ _ _ _
  have hZ_out_pos v_out : 0 < Z_out v_out :=
    discreteZetaSeq_pos _ m_in (hZ_full_pos v_out) (hint_in_bin v_out)
  have hγ₀_m i₁ : Measurable (Function.uncurry (γ₀ i₁)) := (hC_m i₁).div hZ_pack_m
  have hγ₀_bd i₁ v_out v_in : |γ₀ i₁ v_out v_in| ≤ 1 :=
    abs_div_sum_le_one (a := fun j₁ ↦ (discreteCBin _ _ _ _ j₁) ^ s)
      (fun _ ↦ Real.rpow_pos_of_pos (discreteCBin_pos _ _ _ _ _) s) i₁
  have hising_abs (b : Bool) : |ProbabilityTheory.isingSpin b| = 1 := by
    cases b <;> simp [ProbabilityTheory.isingSpin_def]
  have hx_bd i₁ p₁ : |∑ j₀ : Fin n,
      hopfieldHypercubeVec n (e i₁) j₀ * hopfieldHypercubeVec n (e p₁) j₀| ≤ 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc |∑ j₀ : Fin n, hopfieldHypercubeVec n (e i₁) j₀ * hopfieldHypercubeVec n (e p₁) j₀|
        ≤ ∑ j₀ : Fin n, |hopfieldHypercubeVec n (e i₁) j₀ *
            hopfieldHypercubeVec n (e p₁) j₀| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _ : Fin n, (n : ℝ)⁻¹ := Finset.sum_congr rfl fun j₀ _ ↦ by
          simp only [hopfieldHypercubeVec_apply, abs_mul, abs_div, hising_abs, mul_one, one_div,
            div_mul_div_comm, Real.mul_self_sqrt hn_pos.le, abs_of_pos hn_pos]
      _ = 1 := by simp [hn_pos.ne']
  have hphi_in i₁ v_out := discretePhiIntegrable_of_bd (fun _ ↦ μn) m_in zero_le_one
    (hZ_pack_m.comp (measurable_const.prodMk measurable_id))
    ((hγ₀_m i₁).comp (measurable_const.prodMk measurable_id))
    (hZ_full_pos v_out) (hint_in_bin v_out) (hγ₀_bd i₁ v_out)
  let G (ip : Fin (2 ^ n) × Fin (2 ^ n)) (v_out) :=
    discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ ip.1 v_out) *
    discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ ip.2 v_out) *
    (∑ j₀ : Fin n, hopfieldHypercubeVec n (e ip.1) j₀ * hopfieldHypercubeVec n (e ip.2) j₀)
  have hGm ip : Measurable (G ip) :=
    ((measurable_discretePhiOpIter_param _ m_in hZ_pack_m (hγ₀_m ip.1)).mul
      (measurable_discretePhiOpIter_param _ m_in hZ_pack_m (hγ₀_m ip.2))).mul_const _
  have hGbd ip v_out : |G ip v_out| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul ((mul_le_mul (hphi_in ip.1 v_out).2 (hphi_in ip.2 v_out).2
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)) (hx_bd ip.1 ip.2) (abs_nonneg _)
      zero_le_one).trans_eq (mul_one 1)
  have hG_int ip := (discretePhiIntegrable_of_bd (fun _ ↦ μn) m_out zero_le_one hZ_out_m (hGm ip)
    hZ_out_pos hint_out_bin (hGbd ip)).1
  have hstep1 :
      (∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n),
        discreteGammaKBin (fun _ ↦ μn) (fun _ ↦ μn) m_in m_out
          (hopfieldHypercubeVec n ∘ e) c_seq h_out (βBar * √(n : ℝ)) s i₁ p₁ *
          (∑ j₀ : Fin n, hopfieldHypercubeVec n (e i₁) j₀ *
            hopfieldHypercubeVec n (e p₁) j₀)) =
      discretePhiOpIter (fun _ ↦ μn) m_out Z_out (fun v_out ↦ ∑ ip, G ip v_out) := by
    rw [discretePhiOpIter_sum (fun _ ↦ μn) m_out Finset.univ G fun ip _ ↦ hG_int ip,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ ?_
    dsimp only [G]; rw [discreteGammaKBin_def]
    rw [mul_comm, ← discretePhiOpIter_const_mul]
    exact congrArg (discretePhiOpIter (fun _ ↦ μn) m_out Z_out) (funext fun _ ↦ mul_comm _ _)
  have hinner_vout (v_out : Fin r_out → Fin n → ℝ) :
      (∑ ip : Fin (2 ^ n) × Fin (2 ^ n), G ip v_out) =
      (n : ℝ)⁻¹ * ∑ j₀ : Fin n,
        (finiteBetaPhiOpBin βBar (k + 1) q_in c_in (h_base v_out j₀)
          (fun y ↦ Real.tanh (βBar * y))) ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    have hcoord (j₀ : Fin n) :
        (∑ i₁ : Fin (2 ^ n), discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ i₁ v_out) *
          ProbabilityTheory.isingSpin (e i₁ j₀)) =
        s * finiteBetaPhiOpBin βBar (k + 1) q_in c_in (h_base v_out j₀)
          (fun y ↦ Real.tanh (βBar * y)) := by
      have hterm_int i₁ : DiscretePhiIntegrable (fun _ ↦ μn) m_in (Z_full v_out)
          (fun v_in ↦ ProbabilityTheory.isingSpin (e i₁ j₀) * γ₀ i₁ v_out v_in) :=
        (discretePhiIntegrable_of_bd (fun _ ↦ μn) m_in zero_le_one
          (hZ_pack_m.comp (measurable_const.prodMk measurable_id))
          (((hγ₀_m i₁).comp (measurable_const.prodMk measurable_id)).const_mul _)
          (hZ_full_pos v_out) (hint_in_bin v_out) fun v_in ↦ by
            rw [abs_mul, hising_abs, one_mul]; exact hγ₀_bd i₁ v_out v_in).1
      simp_rw [mul_comm _ (ProbabilityTheory.isingSpin _),
        ← discretePhiOpIter_const_mul (fun _ ↦ μn) m_in (Z_full v_out)]
      rw [← discretePhiOpIter_sum (fun _ ↦ μn) m_in Finset.univ _ fun i₁ _ ↦ hterm_int i₁]
      have hsum_spin : (fun v_in ↦ ∑ i₁ : Fin (2 ^ n),
          ProbabilityTheory.isingSpin (e i₁ j₀) * γ₀ i₁ v_out v_in) =
          fun v_in ↦ s * Real.tanh (βBar * (h_base v_out j₀ +
            ∑ l : Fin (k + 1), sflCk q_in l.castSucc * v_in l j₀)) := by
        ext v_in
        simp_rw [γ₀, mul_comm (ProbabilityTheory.isingSpin _),
          sum_discreteGamma0Bin_hypercube hn e c_seq (pack v_out v_in) hs j₀]
        congr 2; rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
        simp only [pack, Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
        dsimp only [h_base]; simp_rw [hc_seq_last, hc_seq_in, hc_seq_out]; ring
      rw [hsum_spin, discretePhiOpIter_const_mul, hZ_split v_out]
      congr 1
      exact (discretePhiOpIter_pi_single (fun _ ↦ μ1) m_in (Z_j v_out) j₀
        (fun w ↦ Real.tanh (βBar * (h_base v_out j₀ +
          ∑ l : Fin (k + 1), sflCk q_in l.castSucc * w l)))
        (fun j w ↦ hZ_j_pos v_out j w) (fun j ↦ (hint_in_1d v_out j).1)).trans
        ((hint_in_1d v_out j₀).2.2 (fun y ↦ Real.tanh (βBar * y)))
    have hfac :
        (∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n), G (i₁, p₁) v_out) =
        (n : ℝ)⁻¹ * ∑ j₀ : Fin n,
          (∑ i₁ : Fin (2 ^ n), discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ i₁ v_out) *
            ProbabilityTheory.isingSpin (e i₁ j₀)) ^ 2 := by
      dsimp only [G]
      have hn_sq i₁ p₁ j₀ : hopfieldHypercubeVec n (e i₁) j₀ * hopfieldHypercubeVec n (e p₁) j₀ =
          (n : ℝ)⁻¹ * (ProbabilityTheory.isingSpin (e i₁ j₀) *
            ProbabilityTheory.isingSpin (e p₁ j₀)) := by
        simp only [hopfieldHypercubeVec_apply, div_mul_div_comm,
          Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
      simp_rw [hn_sq, Finset.mul_sum]
      calc ∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n), ∑ j₀ : Fin n,
            discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ i₁ v_out) *
              discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ p₁ v_out) *
              ((n : ℝ)⁻¹ * (ProbabilityTheory.isingSpin (e i₁ j₀) *
                ProbabilityTheory.isingSpin (e p₁ j₀)))
          = ∑ i₁ : Fin (2 ^ n), ∑ j₀ : Fin n, ∑ p₁ : Fin (2 ^ n),
              discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ i₁ v_out) *
                discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ p₁ v_out) *
                ((n : ℝ)⁻¹ * (ProbabilityTheory.isingSpin (e i₁ j₀) *
                  ProbabilityTheory.isingSpin (e p₁ j₀))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j₀ : Fin n, ∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n),
              discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ i₁ v_out) *
                discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out) (γ₀ p₁ v_out) *
                ((n : ℝ)⁻¹ * (ProbabilityTheory.isingSpin (e i₁ j₀) *
                  ProbabilityTheory.isingSpin (e p₁ j₀))) := Finset.sum_comm
        _ = ∑ j₀ : Fin n, (n : ℝ)⁻¹ *
              (∑ i₁ : Fin (2 ^ n), discretePhiOpIter (fun _ ↦ μn) m_in (Z_full v_out)
                (γ₀ i₁ v_out) * ProbabilityTheory.isingSpin (e i₁ j₀)) ^ 2 := by
            refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₁ _ ↦ ?_; ring
    rw [hfac]; congr 1; refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [hcoord j₀, mul_pow, show s ^ 2 = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
  rw [hstep1]; simp_rw [hinner_vout, discretePhiOpIter_const_mul]; congr 1
  have hmb := finiteBetaPhiOpBin_meas_bounds (k + 1) q_in c_in hc0
    (fun l ↦ hc_d_in ⟨l.1, by omega⟩) hβBar (measurable_tanh_mul βBar)
    (fun y ↦ abs_le.mp (abs_tanh_le_one _))
  have hphi_fin_int (j₀ : Fin n) : DiscretePhiIntegrable (fun _ ↦ μn) m_out Z_out
      (fun v_out ↦ (finiteBetaPhiOpBin βBar (k + 1) q_in c_in (h_base v_out j₀)
        (fun y ↦ Real.tanh (βBar * y))) ^ 2) := by
    have hbm : Measurable (fun v_out : Fin r_out → Fin n → ℝ ↦ h_base v_out j₀) :=
      Continuous.measurable (by fun_prop)
    refine (discretePhiIntegrable_of_bd (fun _ ↦ μn) m_out zero_le_one hZ_out_m
      ((hmb.1.comp hbm).pow_const 2) hZ_out_pos hint_out_bin fun v_out ↦ ?_).1
    simp only [Function.comp_apply]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hab := abs_le.mpr (hmb.2 (h_base v_out j₀))
    nlinarith [abs_nonneg (finiteBetaPhiOpBin βBar (k + 1) q_in c_in
      (h_base v_out j₀) (fun y ↦ Real.tanh (βBar * y)))]
  rw [discretePhiOpIter_sum (fun _ ↦ μn) m_out Finset.univ _ fun j₀ _ ↦ hphi_fin_int j₀]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [hZ_out_prod]
  exact (discretePhiOpIter_pi_single (fun _ ↦ μ1) m_out
    (fun j w ↦ finiteBetaZetaBin βBar (k + 1) q_in c_in
      (sflCk q_d (Fin.last (k + 1 + r_out)) * h_out j +
        ∑ l : Fin r_out, sflCk q_d ⟨k + 1 + l.1, by omega⟩ * w l)) j₀ _
    (fun j w ↦ finiteBetaZetaBin_pos q_in c_in hc0 (fun l ↦ hc_d_in ⟨l.1, by omega⟩) hβBar _)
    (fun j ↦ (hint_out_1d j).1)).trans (hint_out_1d j₀).2.2

/-- Exact finite-`β` hypercube factorization: for any `n ≥ 1`, `l₂ ≥ 1`, hypercube enumeration `e`,
`HasSflRdtAdmissibleParams d p q c`, `βBar > 0`, `s = ±1`, and `j : Fin d`, the finite-system binary
overlap `discreteOverlapX` at `β = βBar * √n` equals `finiteBetaOvlpPFormula d q c βBar j`. -/
theorem discreteOverlapX_hypercube_eq_finiteBetaOvlpP {d m n l₂ : ℕ} (hn : 0 < n) (hl₂ : 0 < l₂)
    (e : Fin (2 ^ n) ≃ (Fin n → Bool)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    {p q c : Fin (d + 2) → ℝ} (h : HasSflRdtAdmissibleParams d p q c)
    {βBar s : ℝ} (hβBar : 0 < βBar) (hs : s = 1 ∨ s = -1) (j : Fin d) :
    let k₁ : ℕ := j.1 + 1
    let r_out : ℕ := d - 1 - j.1
    let m_in : Fin (k₁ + 1) → ℝ := fun k ↦ if k.1 = 0 then 1 else c ⟨k.1, by omega⟩ / βBar
    let m_out : Fin (r_out + 1) → ℝ := fun i ↦ c ⟨k₁ + i.1, by omega⟩ / βBar
    let b_seq : Fin (k₁ + r_out + 1) → ℝ := fun k ↦ sflBk p (Fin.cast (by omega) k)
    let c_seq : Fin (k₁ + r_out + 1) → ℝ := fun k ↦ sflCk q (Fin.cast (by omega) k)
    discreteOverlapX (fun _ : Fin k₁ ↦ sflRdtLevelMeasure m n)
        (fun _ : Fin r_out ↦ sflRdtLevelMeasure m n) (sflRdtLevelMeasure m n)
        m_in m_out (hopfieldHypercubeVec n ∘ e) y_set b_seq c_seq (βBar * √(n : ℝ)) s =
      finiteBetaOvlpPFormula d q c βBar j := by
  intro k₁ r_out m_in m_out b_seq c_seq
  let k : ℕ := j.1
  have hd : k + 1 + r_out = d := by omega
  have hc0 : 0 < c 0 := by rw [h.2.2.2.2.2.2.1]; exact zero_lt_one
  have hm_in_pos : ∀ l : Fin (k + 2), 0 < m_in l := fun l ↦ by
    dsimp only [m_in]; split_ifs with hl
    · exact zero_lt_one
    · rcases l with ⟨lv, hlv⟩; obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero hl
      exact div_pos (by subst hl'; exact h.c_inner_pos ⟨l', by omega⟩) hβBar
  have hm_out_pos : ∀ i : Fin (r_out + 1), 0 < m_out i := fun i ↦ div_pos (by
    convert h.c_inner_pos ⟨k + i.1, by omega⟩ using 2; exact Fin.ext (by simp [k₁]; omega)) hβBar
  obtain ⟨hint_in, hint_out⟩ := discreteZSph_integrable hl₂ m_in m_out hm_in_pos hm_out_pos
    y_set b_seq (βBar * √(n : ℝ)) s
  rw [discreteOverlapX_eq_bin hl₂ m_in m_out (hopfieldHypercubeVec n ∘ e) y_set b_seq c_seq
    (βBar * √(n : ℝ)) s hint_in hint_out]
  let q_d : Fin (k + 1 + r_out + 2) → ℝ := fun i ↦ q (Fin.cast (by omega) i)
  let c_d : Fin (k + 1 + r_out + 2) → ℝ := fun i ↦ c (Fin.cast (by omega) i)
  have hc_d_in : ∀ l : Fin (k + 1 + r_out), 0 < c_d l.castSucc.succ :=
    fun l ↦ h.c_inner_pos ⟨l.1, by omega⟩
  rw [finiteBetaOvlpPFormula_congr hd.symm q q_d c c_d βBar j ⟨k, by omega⟩
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl]
  have hpt (h_out : Fin n → ℝ) := discreteOverlapXBin_hypercube_pt hn e q_d c_d hc0 hc_d_in
    hβBar hs h_out
  have hc_seq_fun : (fun l : Fin (k₁ + r_out + 1) ↦ sflCk q (Fin.cast (by omega) l)) =
      fun l ↦ sflCk q_d (Fin.cast (by omega) l) :=
    funext fun l ↦ by simp only [q_d, ProbabilityTheory.sflRdtC_def]; rfl
  have hpt_eq (h_out : Fin n → ℝ) :
      (∑ i₁ : Fin (2 ^ n), ∑ p₁ : Fin (2 ^ n),
        discreteGammaKBin (fun _ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          (fun _ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) m_in m_out
          (hopfieldHypercubeVec n ∘ e) c_seq h_out (βBar * √(n : ℝ)) s i₁ p₁ *
          (∑ j₀ : Fin n, hopfieldHypercubeVec n (e i₁) j₀ * hopfieldHypercubeVec n (e p₁) j₀)) =
        (n : ℝ)⁻¹ * ∑ j₀ : Fin n, finiteBetaOvlpPKernel βBar q_d c_d ⟨k, by omega⟩
          (sflCk q_d (Fin.last (k + 1 + r_out)) * h_out j₀) := by
    dsimp only [m_in, m_out, c_seq]; rw [hc_seq_fun]; exact hpt h_out
  rw [discreteOverlapXBin_def]; simp only [Function.comp_apply]
  simp_rw [hpt_eq, integral_const_mul]
  obtain ⟨hkm, hkbd⟩ := finiteBetaOvlpPKernel_meas_bounds (k + 1 + r_out) q_d c_d hc0 hc_d_in
    hβBar ⟨k, by omega⟩
  have hint_ker : Integrable (fun z : ℝ ↦ finiteBetaOvlpPKernel βBar q_d c_d ⟨k, by omega⟩
      (sflCk q_d (Fin.last (k + 1 + r_out)) * z)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' ((hkm.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hkbd _).1]; exact (hkbd _).2)
  rw [integral_finsetSum Finset.univ fun j₀ _ ↦ (integral_eval_pi hint_ker j₀).1,
    Finset.sum_congr rfl fun j₀ _ ↦ (integral_eval_pi hint_ker j₀).2]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr hn).ne', one_mul, finiteBetaOvlpPFormula_def]

private lemma tendsto_finiteBetaZetaBin :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (h : ℝ),
      Tendsto (fun βBar : ℝ ↦ finiteBetaZetaBin βBar d q c h) atTop (𝓝 (zetaBinSeq d q c h))
  | 0, q, c, hc0, _, h => by
      simp_rw [finiteBetaZetaBin_zero, zetaBinSeq_zero]
      have h_eq : (fun βBar : ℝ ↦ (2 * Real.cosh (βBar * h)) ^ (c 0 / βBar)) =ᶠ[atTop]
          fun βBar ↦ Real.exp (c 0 * |h|) *
            ((1 + Real.exp (-2 * (βBar * |h|))) ^ (c 0 / βBar)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with βBar hβBar
        have hpos : 0 < 1 + Real.exp (-2 * (βBar * |h|)) := by positivity
        have h2c : 2 * Real.cosh (βBar * h) =
            Real.exp (βBar * |h|) * (1 + Real.exp (-2 * (βBar * |h|))) := by
          rw [Real.cosh_eq, show 2 * ((Real.exp (βBar * h) + Real.exp (-(βBar * h))) / 2) =
            Real.exp (βBar * h) + Real.exp (-(βBar * h)) by ring]
          rcases le_total 0 h with hh | hh
          · rw [abs_of_nonneg hh, mul_add, mul_one, ← Real.exp_add]; congr 2; ring
          · rw [abs_of_nonpos hh, mul_neg, mul_add, mul_one, ← Real.exp_add, add_comm]
            congr 2; ring
        rw [h2c, Real.mul_rpow (Real.exp_pos _).le hpos.le, ← Real.exp_mul]
        congr 2; field_simp [hβBar.ne']
      refine Tendsto.congr' h_eq.symm ?_
      have h_pow : Tendsto (fun βBar : ℝ ↦ (1 + Real.exp (-2 * (βBar * |h|))) ^ (c 0 / βBar)) atTop
          (𝓝 1) := by
        have h_base : Tendsto (fun βBar : ℝ ↦ 1 + Real.exp (-2 * (βBar * |h|))) atTop
            (𝓝 (1 + if h = 0 then 1 else 0)) := by
          by_cases hh : h = 0
          · simp [hh]
          · simp only [hh, ↓reduceIte]
            exact tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp
              (tendsto_const_nhds.neg_mul_atTop (by norm_num)
                (tendsto_id.atTop_mul_const (abs_pos.mpr hh))))
        simpa using h_base.rpow (tendsto_const_nhds.div_atTop tendsto_id)
          (Or.inl (by split_ifs <;> positivity))
      simpa using tendsto_const_nhds.mul h_pow
  | d + 1, q, c, hc0, hc_in, h => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have hc_in_pos : 0 < c (Fin.last d).castSucc.castSucc := by
        cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
      set m : ℝ := c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc
      set a : ℝ := sflCk q (Fin.last d).castSucc
      let bound (z : ℝ) : ℝ := 2 * (zetaBinSeq d q' c' (h + a * z)) ^ m
      have hmeas : ∀ᶠ βBar in atTop, AEStronglyMeasurable
          (fun z : ℝ ↦ (finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m) (gaussianReal 0 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with βBar hβBar
        exact (((finiteBetaZetaBin_bounds d q' c' hc0
          (fun k ↦ hc_in k.castSucc) hβBar).1.comp (by fun_prop)).pow_const m).aestronglyMeasurable
      have hdom : ∀ᶠ βBar in atTop, ∀ᵐ z : ℝ ∂(gaussianReal 0 1),
          ‖(finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m‖ ≤ bound z := by
        filter_upwards [eventually_ge_atTop (max 1 (c (Fin.last (d + 1)).castSucc))] with βBar hβBar
        have hβBar_pos : 0 < βBar := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hβBar)
        have hce : c (Fin.last (d + 1)).castSucc / βBar ≤ 1 :=
          (div_le_one hβBar_pos).mpr (le_trans (le_max_right _ _) hβBar)
        refine ae_of_all _ fun z ↦ ?_
        have hzp := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
          (finiteBetaZetaBin_pos q' c' hc0 (fun k ↦ hc_in k.castSucc) hβBar_pos _).le m)]
        calc (finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m
            ≤ 2 ^ (c (Fin.last (d + 1)).castSucc / βBar) *
                (zetaBinSeq d q' c' (h + a * z)) ^ m :=
              finiteBetaZetaBin_rpow_le q c hc0 hc_in hβBar_pos _
          _ ≤ 2 * (zetaBinSeq d q' c' (h + a * z)) ^ m := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two hce).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg (hzp _).le _)
      have hpt : ∀ᵐ z : ℝ ∂(gaussianReal 0 1),
          Tendsto (fun βBar : ℝ ↦ (finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m) atTop
            (𝓝 ((zetaBinSeq d q' c' (h + a * z)) ^ m)) :=
        ae_of_all _ fun z ↦ (tendsto_finiteBetaZetaBin d q' c' hc0 (fun k ↦ hc_in k.castSucc)
          (h + a * z)).rpow tendsto_const_nhds
          (Or.inl ((zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1 _).ne')
      simpa only [finiteBetaZetaBin_succ, zetaBinSeq_succ] using
        tendsto_integral_filter_of_dominated_convergence bound hmeas hdom
          ((zetaBinSeq_step_integrable q c hc0 hc_in h).const_mul 2) hpt

private lemma tendsto_tanh_mul_barXOpt (x : ℝ) :
    Tendsto (fun βBar : ℝ ↦ Real.tanh (βBar * x)) atTop (𝓝 (barXOpt x)) := by
  have hpos {y : ℝ} (hy : 0 < y) : Tendsto (fun βBar : ℝ ↦ Real.tanh (βBar * y)) atTop (𝓝 1) := by
    have h_eq : (fun βBar : ℝ ↦ Real.tanh (βBar * y)) =ᶠ[atTop]
        fun βBar ↦ (1 - Real.exp (-2 * (βBar * y))) / (1 + Real.exp (-2 * (βBar * y))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with βBar _
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hne : Real.exp (βBar * y) ≠ 0 := Real.exp_ne_zero _
      have hex : Real.exp (-(βBar * y)) = Real.exp (βBar * y) * Real.exp (-2 * (βBar * y)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex]; field_simp [hne]
    refine Tendsto.congr' h_eq.symm ?_
    have hexp : Tendsto (fun βBar : ℝ ↦ Real.exp (-2 * (βBar * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num)
        (tendsto_id.atTop_mul_const hy))
    convert ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num) using 1
    norm_num
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · simpa [barXOpt_def, sign_pos hx] using hpos hx
  · simp [barXOpt_def]
  · simpa [barXOpt_def, sign_neg hx, Real.tanh_neg] using (hpos (neg_pos.mpr hx)).neg

private lemma tendsto_finiteBeta_step {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) (h : ℝ)
    {F_fb : ℝ → ℝ → ℝ} {F_lim : ℝ → ℝ}
    (hFm : ∀ {βBar : ℝ}, 0 < βBar → Measurable (F_fb βBar))
    (hFbd : ∀ {βBar : ℝ}, 0 < βBar → ∀ x, |F_fb βBar x| ≤ 1)
    (hFpt : ∀ x, Tendsto (fun βBar ↦ F_fb βBar x) atTop (𝓝 (F_lim x))) :
    Tendsto (fun βBar ↦ ∫ z : ℝ,
        ((finiteBetaZetaBin βBar d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
            (h + sflCk q (Fin.last d).castSucc * z)) ^
          (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
          finiteBetaZetaBin βBar (d + 1) q c h) *
          F_fb βBar (h + sflCk q (Fin.last d).castSucc * z) ∂(gaussianReal 0 1))
      atTop
      (𝓝 (∫ z : ℝ, gibbsWeightBin d q c h z * F_lim (h + sflCk q (Fin.last d).castSucc * z)
        ∂(gaussianReal 0 1))) := by
  let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
  let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
  set m : ℝ := c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc
  set a : ℝ := sflCk q (Fin.last d).castSucc
  let bound (z : ℝ) : ℝ := 2 * gibbsWeightBin d q c h z
  have hmeas : ∀ᶠ βBar in atTop, AEStronglyMeasurable (fun z : ℝ ↦
      ((finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m / finiteBetaZetaBin βBar (d + 1) q c h) *
        F_fb βBar (h + a * z)) (gaussianReal 0 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with βBar hβBar
    have hm' := (finiteBetaZetaBin_bounds d q' c' hc0 (fun k ↦ hc_in k.castSucc) hβBar).1
    exact ((((hm'.comp (by fun_prop)).pow_const m).div_const _).mul
      ((hFm hβBar).comp (by fun_prop))).aestronglyMeasurable
  have hdom : ∀ᶠ βBar in atTop, ∀ᵐ z : ℝ ∂(gaussianReal 0 1),
      ‖((finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m / finiteBetaZetaBin βBar (d + 1) q c h) *
        F_fb βBar (h + a * z)‖ ≤ bound z := by
    filter_upwards [eventually_ge_atTop (max 1 (c (Fin.last (d + 1)).castSucc))] with βBar hβBar
    have hβBar_pos : 0 < βBar := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hβBar)
    have hce : c (Fin.last (d + 1)).castSucc / βBar ≤ 1 :=
      (div_le_one hβBar_pos).mpr (le_trans (le_max_right _ _) hβBar)
    refine ae_of_all _ fun z ↦ ?_
    have hZp := (zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).2.1 h
    have hzp' := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
    have hZbd := (finiteBetaZetaBin_bounds (d + 1) q c hc0 hc_in hβBar_pos).2 h
    have hw_nn : 0 ≤ (finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m /
        finiteBetaZetaBin βBar (d + 1) q c h :=
      div_nonneg (Real.rpow_nonneg
        (finiteBetaZetaBin_pos q' c' hc0 (fun k ↦ hc_in k.castSucc) hβBar_pos _).le m)
        (le_trans hZp.le hZbd.1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    refine (mul_le_of_le_one_right hw_nn (hFbd hβBar_pos _)).trans ?_
    have hnum : (finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m ≤
        2 * (zetaBinSeq d q' c' (h + a * z)) ^ m :=
      (finiteBetaZetaBin_rpow_le q c hc0 hc_in hβBar_pos _).trans
        (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two hce).trans_eq
          (Real.rpow_one 2)) (Real.rpow_nonneg (hzp' _).le _))
    dsimp only [bound]; rw [gibbsWeightBin_def]
    calc (finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m / finiteBetaZetaBin βBar (d + 1) q c h
        ≤ (2 * (zetaBinSeq d q' c' (h + a * z)) ^ m) / zetaBinSeq (d + 1) q c h := div_le_div₀
          (mul_nonneg zero_le_two (Real.rpow_nonneg (hzp' _).le _)) hnum hZp hZbd.1
      _ = 2 * ((zetaBinSeq d q' c' (h + a * z)) ^ m / zetaBinSeq (d + 1) q c h) := by ring
  have hpt : ∀ᵐ z : ℝ ∂(gaussianReal 0 1), Tendsto (fun βBar : ℝ ↦
      ((finiteBetaZetaBin βBar d q' c' (h + a * z)) ^ m / finiteBetaZetaBin βBar (d + 1) q c h) *
        F_fb βBar (h + a * z)) atTop (𝓝 (gibbsWeightBin d q c h z * F_lim (h + a * z))) := by
    refine ae_of_all _ fun z ↦ Tendsto.mul ?_ (hFpt (h + a * z))
    have hZp := (zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).2.1 h
    have hzp' := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
    exact ((tendsto_finiteBetaZetaBin d q' c' hc0 (fun k ↦ hc_in k.castSucc)
      (h + a * z)).rpow tendsto_const_nhds (Or.inl (hzp' _).ne')).div
      (tendsto_finiteBetaZetaBin (d + 1) q c hc0 hc_in h) hZp.ne'
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hdom
    (((zetaBinSeq_step_integrable q c hc0 hc_in h).div_const _).const_mul 2) hpt

private lemma tendsto_finiteBetaPhiOpBin :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (h : ℝ),
      Tendsto (fun βBar : ℝ ↦ finiteBetaPhiOpBin βBar d q c h (fun y ↦ Real.tanh (βBar * y))) atTop
        (𝓝 (phiOpBin d q c h barXOpt))
  | 0, _, _, _, _, h => by
      simpa only [finiteBetaPhiOpBin_zero, phiOpBin_zero] using tendsto_tanh_mul_barXOpt h
  | d + 1, q, c, hc0, hc_in, h => by
      simpa only [finiteBetaPhiOpBin_succ, phiOpBin_succ, gibbsWeightBin_def] using
        tendsto_finiteBeta_step q c hc0 hc_in h
          (F_fb := fun βBar x ↦ finiteBetaPhiOpBin βBar d (fun i ↦ q i.castSucc)
            (fun i ↦ c i.castSucc) x (fun y ↦ Real.tanh (βBar * y)))
          (F_lim := fun x ↦ phiOpBin d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) x barXOpt)
          (fun hβBar ↦ (finiteBetaPhiOpBin_meas_bounds d (fun i ↦ q i.castSucc)
            (fun i ↦ c i.castSucc) hc0 (fun k ↦ hc_in k.castSucc)
            hβBar (measurable_tanh_mul _) (fun y ↦ abs_le.mp (abs_tanh_le_one _))).1)
          (fun hβBar x ↦ abs_le.mpr ((finiteBetaPhiOpBin_meas_bounds d (fun i ↦ q i.castSucc)
            (fun i ↦ c i.castSucc) hc0 (fun k ↦ hc_in k.castSucc) hβBar (measurable_tanh_mul _)
            (fun y ↦ abs_le.mp (abs_tanh_le_one _))).2 x))
          (fun x ↦ tendsto_finiteBetaPhiOpBin d _ _ hc0 (fun k ↦ hc_in k.castSucc) x)

private lemma tendsto_finiteBetaOvlpPKernel :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (j : Fin d) (h : ℝ),
      Tendsto (fun βBar : ℝ ↦ finiteBetaOvlpPKernel βBar q c j h) atTop (𝓝 (ovlpPKernel q c j h))
  | 0, _, _, _, _, j, _ => Fin.elim0 j
  | d + 1, q, c, hc0, hc_in, j, h => by
      refine Fin.lastCases (motive := fun j ↦
          Tendsto (fun βBar ↦ finiteBetaOvlpPKernel βBar q c j h) atTop (𝓝 (ovlpPKernel q c j h)))
        ?_ (fun i : Fin d ↦ ?_) j
      · simp_rw [finiteBetaOvlpPKernel, Fin.lastCases_last, ovlpPKernel_last]
        exact (tendsto_finiteBetaPhiOpBin (d + 1) q c hc0 hc_in h).pow 2
      · simpa only [finiteBetaOvlpPKernel, Fin.lastCases_castSucc, ovlpPKernel_castSucc_eq_level,
          phiOpBinLevel_def, gibbsWeightBin_def] using
          tendsto_finiteBeta_step q c hc0 hc_in h
            (F_fb := fun βBar x ↦ finiteBetaOvlpPKernel βBar (fun k ↦ q k.castSucc)
              (fun k ↦ c k.castSucc) i x)
            (F_lim := ovlpPKernel (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc) i)
            (fun hβBar ↦ (finiteBetaOvlpPKernel_meas_bounds d (fun k ↦ q k.castSucc)
              (fun k ↦ c k.castSucc) hc0 (fun k ↦ hc_in k.castSucc) hβBar i).1)
            (fun hβBar x ↦ abs_le.mpr (by
              have hb := (finiteBetaOvlpPKernel_meas_bounds d (fun k ↦ q k.castSucc)
                (fun k ↦ c k.castSucc) hc0 (fun k ↦ hc_in k.castSucc) hβBar i).2 x
              exact ⟨by linarith [hb.1], hb.2⟩))
            (fun x ↦ tendsto_finiteBetaOvlpPKernel d _ _ hc0 (fun k ↦ hc_in k.castSucc) i x)

/-- Zero-temperature (`βBar → ∞`) overlap convergence (`eq:ovlpeq1`): for any `n ≥ 1`, `l₂ ≥ 1`,
hypercube enumeration `e`, `HasSflRdtAdmissibleParams d p q c`, `s = ±1`, and `j : Fin d`, the
finite-system binary overlap `discreteOverlapX` converges to `ovlpPFormula d q c j` as `βBar → ∞`.
-/
theorem tendsto_discreteOverlapX_hypercube_ovlpPFormula {d m n l₂ : ℕ} (hn : 0 < n) (hl₂ : 0 < l₂)
    (e : Fin (2 ^ n) ≃ (Fin n → Bool)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    {p q c : Fin (d + 2) → ℝ} (h : HasSflRdtAdmissibleParams d p q c)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin d) :
    let k₁ : ℕ := j.1 + 1
    let r_out : ℕ := d - 1 - j.1
    let b_seq : Fin (k₁ + r_out + 1) → ℝ := fun k ↦ sflBk p (Fin.cast (by omega) k)
    let c_seq : Fin (k₁ + r_out + 1) → ℝ := fun k ↦ sflCk q (Fin.cast (by omega) k)
    Tendsto (fun βBar : ℝ ↦
        discreteOverlapX (fun _ : Fin k₁ ↦ sflRdtLevelMeasure m n)
          (fun _ : Fin r_out ↦ sflRdtLevelMeasure m n) (sflRdtLevelMeasure m n)
          (fun k ↦ if k.1 = 0 then 1 else c ⟨k.1, by omega⟩ / βBar)
          (fun i ↦ c ⟨k₁ + i.1, by omega⟩ / βBar)
          (hopfieldHypercubeVec n ∘ e) y_set b_seq c_seq (βBar * √(n : ℝ)) s)
      atTop (𝓝 (ovlpPFormula d q c j)) := by
  intro k₁ r_out b_seq c_seq
  have hc0 : 0 < c 0 := by rw [h.2.2.2.2.2.2.1]; exact zero_lt_one
  have h_eq : (fun βBar : ℝ ↦ discreteOverlapX (fun _ : Fin k₁ ↦ sflRdtLevelMeasure m n)
        (fun _ : Fin r_out ↦ sflRdtLevelMeasure m n) (sflRdtLevelMeasure m n)
        (fun k ↦ if k.1 = 0 then 1 else c ⟨k.1, by omega⟩ / βBar)
        (fun i ↦ c ⟨k₁ + i.1, by omega⟩ / βBar)
        (hopfieldHypercubeVec n ∘ e) y_set b_seq c_seq (βBar * √(n : ℝ)) s) =ᶠ[atTop]
      fun βBar ↦ finiteBetaOvlpPFormula d q c βBar j := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with βBar hβBar
    exact discreteOverlapX_hypercube_eq_finiteBetaOvlpP hn hl₂ e y_set h hβBar hs j
  refine Tendsto.congr' h_eq.symm ?_
  have hmeas : ∀ᶠ βBar in atTop, AEStronglyMeasurable
      (fun z_out : ℝ ↦ finiteBetaOvlpPKernel βBar q c j (sflCk q (Fin.last d) * z_out))
      (gaussianReal 0 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with βBar hβBar
    exact ((finiteBetaOvlpPKernel_meas_bounds d q c hc0 h.c_inner_pos hβBar j).1.comp
      (by fun_prop)).aestronglyMeasurable
  have hdom : ∀ᶠ βBar in atTop, ∀ᵐ z_out : ℝ ∂(gaussianReal 0 1),
      ‖finiteBetaOvlpPKernel βBar q c j (sflCk q (Fin.last d) * z_out)‖ ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with βBar hβBar
    refine ae_of_all _ fun z_out ↦ ?_
    have hbd := (finiteBetaOvlpPKernel_meas_bounds d q c hc0 h.c_inner_pos hβBar j).2
      (sflCk q (Fin.last d) * z_out)
    rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
  have hpt : ∀ᵐ z_out : ℝ ∂(gaussianReal 0 1), Tendsto
      (fun βBar : ℝ ↦ finiteBetaOvlpPKernel βBar q c j (sflCk q (Fin.last d) * z_out)) atTop
      (𝓝 (ovlpPKernel q c j (sflCk q (Fin.last d) * z_out))) :=
    ae_of_all _ fun z_out ↦
      tendsto_finiteBetaOvlpPKernel d q c hc0 h.c_inner_pos j (sflCk q (Fin.last d) * z_out)
  simpa only [finiteBetaOvlpPFormula_def, ovlpPFormula_def] using
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas hdom
      (integrable_const 1) hpt


end Papers.arxiv_2312_00071
