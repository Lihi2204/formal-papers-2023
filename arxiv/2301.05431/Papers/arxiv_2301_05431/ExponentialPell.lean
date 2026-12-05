module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kızıldere Mutlu, Maohua Le, Gökhan
   Soydan, "An elementary approach to the generalized Ramanujan-Nagell equation",
   arXiv:2301.05431, https://arxiv.org/abs/2301.05431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_05431/README.md.
-/

public import Papers.arxiv_2301_05431.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
import TauCeti.NumberTheory.NumberField.Global.Orders.NarrowPic
import TauCeti.NumberTheory.NumberField.Global.Orders.NarrowPic.RayClass
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.NarrowPic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.QuadraticOrder.NormOne
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Exponential Diophantine Pell Representation (Lemma 2.5) for `arXiv:2301.05431`

This module formalizes the Pell equation parameterization (`eq.2.33`, `eq.2.34`), the ring
isomorphism $\mathbb{Z}[\sqrt{D}] \simeq \mathcal{O}_{4D}$, the fundamental ideal-theoretic
decomposition lemma (`lem.2.5`) for $X^2 - D Y^2 = K^Z$ under `properClassNumber D`, and the
explicit counterexamples documenting why `properClassNumber` (and per-solution parameters) cannot
be replaced by `wideClassNumber` or a single composite-base parameter triple.

## Main declarations

- `Papers.arxiv_2301_05431.pell_sol_zsqrtd_representation`,
  `Papers.arxiv_2301_05431.pell_sol_representation`: full sign/power characterization of all
  integer solutions of $U^2 - D V^2 = 1$ (`eq.2.33`).
- `Papers.arxiv_2301_05431.pell_y_dvd_of_sol`: divisibility `Pell.fundOneY D ∣ V` (`eq.2.34`).
- `Papers.arxiv_2301_05431.zsqrtdEquivOrder`: ring isomorphism
  `ℤ√D ≃+* TauCeti.QuadraticOrder.toSubalgebra (4 * D) _` matching norms.
- `Papers.arxiv_2301_05431.lemma2_5`: ideal-theoretic factorization of solutions to
  $X^2 - D Y^2 = K^Z$ with $Z_1 \mid h^+(4D)$ (`lem.2.5`, `eq.2.36`, `eq.2.37`).
- `Papers.arxiv_2301_05431.lemma2_5_wide_counterexample`: genuine-carrier counterexample at
  $D = 3, K = 11$ showing `wideClassNumber 3 = 1` does not suffice for `lem.2.5`.
- `Papers.arxiv_2301_05431.lemma2_5_single_class_counterexample`: genuine-carrier counterexample
  at $D = 2, K = 119$ showing no single base `(X₁, Y₁, Z₁)` represents all solutions when $K$ is
  composite.

## Source correspondence

- `main.tex` lines 310–347 (–,
  ).
-/

public section

namespace Papers.arxiv_2301_05431

section PellRepresentation

private lemma two_le_of_pos_not_isSquare {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) :
    2 ≤ D := by
  by_contra hlt
  have h1 : D = 1 := by omega
  subst h1
  exact hns ⟨1, by ring⟩

private lemma coe_solution₁_mul {D : ℤ} (a b : Pell.Solution₁ D) :
    ((a * b : Pell.Solution₁ D) : ℤ√D) = (a : ℤ√D) * (b : ℤ√D) := rfl

private lemma coe_solution₁_neg {D : ℤ} (a : Pell.Solution₁ D) :
    ((-a : Pell.Solution₁ D) : ℤ√D) = -(a : ℤ√D) := rfl

private lemma coe_solution₁_pow {D : ℤ} (a : Pell.Solution₁ D) :
    ∀ n : ℕ, ((a ^ n : Pell.Solution₁ D) : ℤ√D) = (a : ℤ√D) ^ n
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ, pow_succ, coe_solution₁_mul, coe_solution₁_pow a n]

private lemma toReal_solution₁ {D : ℤ} (hD : 0 ≤ D) (a : Pell.Solution₁ D) :
    Zsqrtd.toReal hD (a : ℤ√D) = (a.x : ℝ) + (a.y : ℝ) * Real.sqrt (D : ℝ) := by
  rw [Zsqrtd.toReal_apply]
  rfl

/-- Every integer solution `(U, V)` of $U^2 - D V^2 = 1$ for positive nonsquare $D$ has the form
`± (Pell.fundOneSol D ^ n)` in `ℤ√D`. -/
theorem pell_sol_zsqrtd_representation {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {U V : ℤ} (hsol : U ^ 2 - D * V ^ 2 = 1) :
    ∃ (l1 : ℤ) (n : ℤ), (l1 = 1 ∨ l1 = -1) ∧
      (⟨U, V⟩ : ℤ√D) = l1 • ((Pell.fundOneSol D ^ n : Pell.Solution₁ D) : ℤ√D) := by
  have hD2 : 2 ≤ D := two_le_of_pos_not_isSquare hD hns
  have hfund := Pell.isFundamental_fundOneSol hD2 hns
  let a : Pell.Solution₁ D := Pell.Solution₁.mk U V hsol
  obtain ⟨n, hn | hn⟩ := hfund.eq_zpow_or_neg_zpow a
  · refine ⟨1, n, Or.inl rfl, ?_⟩
    rw [one_zsmul, ← Pell.Solution₁.coe_mk U V hsol]
    exact congrArg (fun s : Pell.Solution₁ D ↦ (s : ℤ√D)) hn
  · refine ⟨-1, n, Or.inr rfl, ?_⟩
    rw [neg_one_zsmul, ← Pell.Solution₁.coe_mk U V hsol, ← coe_solution₁_neg]
    exact congrArg (fun s : Pell.Solution₁ D ↦ (s : ℤ√D)) hn

/-- Every integer solution `(U, V)` of $U^2 - D V^2 = 1$ for positive nonsquare $D$ satisfies
$U + V\sqrt{D} = \lambda_1 (U_1 + \lambda_2 V_1 \sqrt{D})^m$ with $\lambda_1, \lambda_2 \in
\{1, -1\}$ and $m \in \mathbb{N}$ (`eq.2.33`). -/
theorem pell_sol_representation {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {U V : ℤ} (hsol : U ^ 2 - D * V ^ 2 = 1) :
    ∃ (l1 l2 : ℤ) (m : ℕ), (l1 = 1 ∨ l1 = -1) ∧ (l2 = 1 ∨ l2 = -1) ∧
      (U : ℝ) + (V : ℝ) * Real.sqrt (D : ℝ) =
        (l1 : ℝ) * ((Pell.fundOneX D : ℝ) +
          (l2 : ℝ) * (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ)) ^ m := by
  obtain ⟨l1, n, hl1, hrep⟩ := pell_sol_zsqrtd_representation hD hns hsol
  have hr := congrArg (Zsqrtd.toReal hD.le) hrep
  have hL : Zsqrtd.toReal hD.le (⟨U, V⟩ : ℤ√D) = (U : ℝ) + (V : ℝ) * Real.sqrt (D : ℝ) := by
    simp [Zsqrtd.toReal_apply]
  rw [hL, map_zsmul, zsmul_eq_mul] at hr
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine ⟨l1, 1, m, hl1, Or.inl rfl, ?_⟩
    rw [zpow_natCast, coe_solution₁_pow, map_pow, toReal_solution₁ hD.le] at hr
    simpa [Pell.fundOneX_def, Pell.fundOneY_def] using hr
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have hn_eq : n = -(k : ℤ) := by omega
    refine ⟨l1, -1, k, hl1, Or.inr rfl, ?_⟩
    rw [hn_eq, zpow_neg, zpow_natCast, ← inv_pow, coe_solution₁_pow, map_pow,
      toReal_solution₁ hD.le, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv] at hr
    rw [hr]
    simp [Pell.fundOneX_def, Pell.fundOneY_def]

/-- For positive nonsquare $D$, every integer solution `(U, V)` of $U^2 - D V^2 = 1$ satisfies
`Pell.fundOneY D ∣ V` (`eq.2.34`). -/
theorem pell_y_dvd_of_sol {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {U V : ℤ} (hsol : U ^ 2 - D * V ^ 2 = 1) : Pell.fundOneY D ∣ V := by
  have hD2 : 2 ≤ D := two_le_of_pos_not_isSquare hD hns
  have hfund := Pell.isFundamental_fundOneSol hD2 hns
  let a : Pell.Solution₁ D := Pell.Solution₁.mk U V hsol
  obtain ⟨n, hn | hn⟩ := hfund.eq_zpow_or_neg_zpow a
  · have hy : V = (Pell.fundOneSol D ^ n).y := by
      simpa [a] using congrArg Pell.Solution₁.y hn
    rw [hy, Pell.fundOneY_def]
    exact Pell.y_dvd_y_zpow (Pell.fundOneSol D) n
  · have hy : V = -(Pell.fundOneSol D ^ n).y := by
      simpa [a, Pell.Solution₁.y_neg] using congrArg Pell.Solution₁.y hn
    rw [hy, Pell.fundOneY_def]
    exact dvd_neg.mpr (Pell.y_dvd_y_zpow (Pell.fundOneSol D) n)

end PellRepresentation

section RingBridge

private lemma mem_toSubalgebra_half (D : ℤ) (x y : ℤ) :
    (⟨(x : ℚ), (y : ℚ) / 2⟩ : QuadraticAlgebra ℚ ((4 * D : ℤ) : ℚ) 0) ∈
      TauCeti.QuadraticOrder.toSubalgebra (4 * D) (Or.inl (Int.mul_emod_right 4 D)) := by
  rw [TauCeti.QuadraticOrder.mem_toSubalgebra_iff]
  refine ⟨x - 2 * D * y, y, ?_⟩
  rw [zsmul_eq_mul, mul_one, zsmul_eq_mul]
  ext
  · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      TauCeti.QuadraticOrder.generator_re]
    push_cast
    ring
  · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      TauCeti.QuadraticOrder.generator_im]
    push_cast
    ring

private def zsqrtdToOrderFun (D : ℤ) (z : ℤ√D) :
    TauCeti.QuadraticOrder.toSubalgebra (4 * D) (Or.inl (Int.mul_emod_right 4 D)) :=
  ⟨⟨(z.re : ℚ), (z.im : ℚ) / 2⟩, mem_toSubalgebra_half D z.re z.im⟩

private noncomputable def orderToZsqrtdFun (D : ℤ)
    (w : TauCeti.QuadraticOrder.toSubalgebra (4 * D) (Or.inl (Int.mul_emod_right 4 D))) :
    ℤ√D :=
  let q := (TauCeti.QuadraticOrder.equivToSubalgebra (4 * D)
    (Or.inl (Int.mul_emod_right 4 D))).symm w
  ⟨q.re + 2 * D * q.im, q.im⟩

private lemma zsqrtdToOrderFun_left_inv (D : ℤ) (z : ℤ√D) :
    orderToZsqrtdFun D (zsqrtdToOrderFun D z) = z := by
  dsimp only [orderToZsqrtdFun]
  set e := TauCeti.QuadraticOrder.equivToSubalgebra (4 * D) (Or.inl (Int.mul_emod_right 4 D))
  set q₀ : QuadraticAlgebra ℤ ((4 * D - (4 * D) ^ 2) / 4) (4 * D) := ⟨z.re - 2 * D * z.im, z.im⟩
  have hq₀ : e q₀ = zsqrtdToOrderFun D z := by
    apply Subtype.ext
    rw [TauCeti.QuadraticOrder.coe_equivToSubalgebra_apply, TauCeti.QuadraticOrder.lift_apply]
    rw [zsmul_eq_mul, mul_one, zsmul_eq_mul]
    ext
    · dsimp only [q₀, zsqrtdToOrderFun]
      rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        TauCeti.QuadraticOrder.generator_re]
      push_cast
      ring
    · dsimp only [q₀, zsqrtdToOrderFun]
      rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        TauCeti.QuadraticOrder.generator_im]
      ring
  have hsymm : e.symm (zsqrtdToOrderFun D z) = q₀ := (e.symm_apply_eq).mpr hq₀.symm
  rw [hsymm]
  ext <;> simp [q₀]

private lemma zsqrtdToOrderFun_right_inv (D : ℤ)
    (w : TauCeti.QuadraticOrder.toSubalgebra (4 * D) (Or.inl (Int.mul_emod_right 4 D))) :
    zsqrtdToOrderFun D (orderToZsqrtdFun D w) = w := by
  dsimp only [orderToZsqrtdFun]
  set e := TauCeti.QuadraticOrder.equivToSubalgebra (4 * D) (Or.inl (Int.mul_emod_right 4 D))
  set q := e.symm w
  have hw : (w : QuadraticAlgebra ℚ ((4 * D : ℤ) : ℚ) 0) =
      TauCeti.QuadraticOrder.lift (4 * D) (Or.inl (Int.mul_emod_right 4 D)) q := by
    have := congrArg (fun x : TauCeti.QuadraticOrder.toSubalgebra (4 * D)
        (Or.inl (Int.mul_emod_right 4 D)) ↦
      (x : QuadraticAlgebra ℚ ((4 * D : ℤ) : ℚ) 0)) (e.apply_symm_apply w)
    rw [TauCeti.QuadraticOrder.coe_equivToSubalgebra_apply] at this
    exact this.symm
  apply Subtype.ext
  rw [hw, TauCeti.QuadraticOrder.lift_apply]
  rw [zsmul_eq_mul, mul_one, zsmul_eq_mul]
  ext
  · dsimp only [zsqrtdToOrderFun, orderToZsqrtdFun]
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      TauCeti.QuadraticOrder.generator_re]
    push_cast
    ring
  · dsimp only [zsqrtdToOrderFun, orderToZsqrtdFun]
    rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      TauCeti.QuadraticOrder.generator_im]
    ring

/-- Canonical ring isomorphism `ℤ√D ≃+* TauCeti.QuadraticOrder.toSubalgebra (4 * D) _` sending
`⟨x, y⟩` to `x + (y / 2) √(4D)`. -/
noncomputable def zsqrtdEquivOrder (D : ℤ) :
    ℤ√D ≃+* TauCeti.QuadraticOrder.toSubalgebra (4 * D) (Or.inl (Int.mul_emod_right 4 D)) where
  toFun := zsqrtdToOrderFun D
  invFun := orderToZsqrtdFun D
  left_inv := zsqrtdToOrderFun_left_inv D
  right_inv := zsqrtdToOrderFun_right_inv D
  map_mul' a b := by
    apply Subtype.ext
    ext
    · simp only [zsqrtdToOrderFun, Subalgebra.coe_mul, QuadraticAlgebra.re_mul, Zsqrtd.re_mul]
      push_cast
      ring
    · simp only [zsqrtdToOrderFun, Subalgebra.coe_mul, QuadraticAlgebra.im_mul, Zsqrtd.im_mul]
      push_cast
      ring
  map_add' a b := by
    apply Subtype.ext
    ext
    · simp [zsqrtdToOrderFun]
    · simp [zsqrtdToOrderFun]; ring

/-- Ambient coordinate formula for `zsqrtdEquivOrder D z` in `QuadraticAlgebra ℚ (4 * D) 0`. -/
@[simp]
theorem coe_zsqrtdEquivOrder (D : ℤ) (z : ℤ√D) :
    ((zsqrtdEquivOrder D z :
        TauCeti.QuadraticOrder.toSubalgebra (4 * D) (Or.inl (Int.mul_emod_right 4 D))) :
      QuadraticAlgebra ℚ ((4 * D : ℤ) : ℚ) 0) = ⟨(z.re : ℚ), (z.im : ℚ) / 2⟩ := by
  dsimp [zsqrtdEquivOrder, zsqrtdToOrderFun]

/-- `zsqrtdEquivOrder` identifies `Zsqrtd.norm` with `Algebra.norm ℤ` on the quadratic order. -/
@[simp]
theorem algebraNorm_zsqrtdEquivOrder (D : ℤ) (z : ℤ√D) :
    Algebra.norm ℤ (zsqrtdEquivOrder D z) = z.norm := by
  apply Int.cast_injective (α := ℚ)
  rw [← TauCeti.QuadraticOrder.norm_coe, coe_zsqrtdEquivOrder, QuadraticAlgebra.norm_def,
    Zsqrtd.norm_def]
  push_cast
  ring

/-- `zsqrtdEquivOrder` identifies `Zsqrtd.norm` with `Algebra.norm ℚ` in
`QuadraticAlgebra ℚ (4 * D) 0`. -/
theorem algebraNormRat_zsqrtdEquivOrder (D : ℤ) (z : ℤ√D) :
    Algebra.norm ℚ ((zsqrtdEquivOrder D z :
        TauCeti.QuadraticOrder.toSubalgebra (4 * D) (Or.inl (Int.mul_emod_right 4 D))) :
      QuadraticAlgebra ℚ ((4 * D : ℤ) : ℚ) 0) = (z.norm : ℚ) := by
  rw [Algebra.norm_quadraticAlgebra_apply, TauCeti.QuadraticOrder.norm_coe,
    algebraNorm_zsqrtdEquivOrder]

end RingBridge

section Lemma2_5

private lemma isCoprime_dvd {a b d : ℤ} (h : IsCoprime a b) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ 1 := by
  obtain ⟨u, v, huv⟩ := h
  rw [← huv]
  exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)

private lemma isCoprime_int_iff_gcd {a b : ℤ} : IsCoprime a b ↔ Int.gcd a b = 1 := by
  constructor
  · intro h
    have hd : (Int.gcd a b : ℤ) ∣ 1 :=
      isCoprime_dvd h (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
    have hle : (Int.gcd a b : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd
    have hge : 1 ≤ Int.gcd a b := by
      by_contra h0
      have hgz : Int.gcd a b = 0 := by omega
      obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp hgz
      obtain ⟨u, v, huv⟩ := h
      simp at huv
    omega
  · intro h
    refine ⟨Int.gcdA a b, Int.gcdB a b, ?_⟩
    have hg := Int.gcd_eq_gcd_ab a b
    rw [h, Nat.cast_one] at hg
    linarith

private lemma isCoprime_base_of_sol {D K X Y : ℤ} {Z : ℕ} (hDK : IsCoprime D K)
    (hXY : IsCoprime X Y) (hZ : 0 < Z) (hsol : X ^ 2 - D * Y ^ 2 = K ^ Z) :
    IsCoprime K X := by
  set d : ℤ := (Int.gcd K X : ℤ)
  have hdK : d ∣ K := Int.gcd_dvd_left K X
  have hdX : d ∣ X := Int.gcd_dvd_right K X
  have hdKZ : d ∣ K ^ Z := dvd_pow hdK hZ.ne'
  have hdDY2 : d ∣ D * Y ^ 2 := by
    have h : D * Y ^ 2 = X ^ 2 - K ^ Z := by linarith
    rw [h]
    exact dvd_sub (dvd_pow hdX two_ne_zero) hdKZ
  have hdY2 : d ∣ Y ^ 2 := by
    obtain ⟨u, v, huv⟩ := hDK
    have h1 : Y ^ 2 = u * (D * Y ^ 2) + (v * Y ^ 2) * K := by
      calc Y ^ 2 = (u * D + v * K) * Y ^ 2 := by rw [huv, one_mul]
        _ = u * (D * Y ^ 2) + (v * Y ^ 2) * K := by ring
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_right hdDY2 u) (dvd_mul_of_dvd_right hdK _)
  have hd1 : d ∣ 1 := isCoprime_dvd (hXY.pow_right (n := 2)) hdX hdY2
  have hle : d ≤ 1 := Int.le_of_dvd zero_lt_one hd1
  have hpos : 0 < Int.gcd K X := by
    by_contra h0
    have hgz : Int.gcd K X = 0 := by omega
    obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp hgz
    have hY1 : IsUnit Y := isCoprime_zero_left.mp hXY
    have hD1 : IsUnit D := isCoprime_zero_right.mp hDK
    rw [zero_pow hZ.ne'] at hsol
    rcases Int.isUnit_iff.mp hD1 with rfl | rfl <;>
      rcases Int.isUnit_iff.mp hY1 with rfl | rfl <;> norm_num at hsol
  have hgcd1 : Int.gcd K X = 1 := by omega
  exact isCoprime_int_iff_gcd.mpr hgcd1

private lemma isCoprime_of_mul_pow_eq {D : ℤ} {v z : ℤ√D} {t : ℕ} (ht : 0 < t)
    {X Y : ℤ} (hXY : IsCoprime X Y) (heq : v * z ^ t = ⟨X, Y⟩) :
    IsCoprime z.re z.im := by
  set g : ℤ := (Int.gcd z.re z.im : ℤ)
  by_cases hg0 : Int.gcd z.re z.im = 0
  · obtain ⟨hre0, him0⟩ := Int.gcd_eq_zero_iff.mp hg0
    have hz0 : z = 0 := Zsqrtd.ext hre0 him0
    rw [hz0, zero_pow ht.ne', mul_zero] at heq
    have hX0 : X = 0 := by simpa using congrArg Zsqrtd.re heq.symm
    have hY0 : Y = 0 := by simpa using congrArg Zsqrtd.im heq.symm
    subst hX0; subst hY0
    obtain ⟨u, v, huv⟩ := hXY
    simp at huv
  have hgpos : 0 < g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg0)
  let z₀ : ℤ√D := ⟨z.re / g, z.im / g⟩
  have hz_eq : z = (g : ℤ√D) * z₀ := by
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, z₀]
      have h := (Int.mul_ediv_cancel' (Int.gcd_dvd_left z.re z.im)).symm
      linarith
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, z₀]
      have h := (Int.mul_ediv_cancel' (Int.gcd_dvd_right z.re z.im)).symm
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hpow : z ^ (m + 1) = (g : ℤ√D) * ((g : ℤ√D) ^ m * z₀ ^ (m + 1)) := by
    rw [hz_eq, mul_pow, pow_succ']
    ring
  rw [hpow] at heq
  set w := v * ((g : ℤ√D) ^ m * z₀ ^ (m + 1))
  have heq' : (g : ℤ√D) * w = ⟨X, Y⟩ := by
    calc (g : ℤ√D) * w = v * ((g : ℤ√D) * ((g : ℤ√D) ^ m * z₀ ^ (m + 1))) := by ring
      _ = ⟨X, Y⟩ := heq
  have hgX : g ∣ X := by
    refine ⟨w.re, ?_⟩
    have := congrArg Zsqrtd.re heq'
    simpa [Zsqrtd.re_mul] using this.symm
  have hgY : g ∣ Y := by
    refine ⟨w.im, ?_⟩
    have := congrArg Zsqrtd.im heq'
    simpa [Zsqrtd.im_mul] using this.symm
  have hg1 : g ∣ 1 := isCoprime_dvd hXY hgX hgY
  have hle : g ≤ 1 := Int.le_of_dvd zero_lt_one hg1
  have hgcd1 : Int.gcd z.re z.im = 1 := by omega
  exact isCoprime_int_iff_gcd.mpr hgcd1

private lemma frac_mul_le_mul_right {R : Type*} [CommRing R] {S : Submonoid R}
    {P : Type*} [CommRing P] [Algebra R P] {I₁ I₂ K : FractionalIdeal S P}
    (h : I₁ ≤ I₂) : I₁ * K ≤ I₂ * K :=
  FractionalIdeal.mul_le.mpr fun _ ha _ hb ↦ FractionalIdeal.mul_mem_mul (h ha) hb

private lemma span_mul_ideal_pow_le {R : Type*} [CommRing R] (α K_R αbar : R) (Z : ℕ)
    (hprod : α * αbar = K_R ^ Z) :
    ∀ n : ℕ, Ideal.span {α} * (Ideal.span {K_R, αbar}) ^ n ≤
      Ideal.span {K_R ^ n * α, K_R ^ Z}
  | 0 => by
    rw [pow_zero, mul_one, pow_zero, one_mul]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp)))
  | n + 1 => by
    rw [pow_succ, ← mul_assoc]
    refine le_trans (Ideal.mul_mono_left (span_mul_ideal_pow_le α K_R αbar Z hprod n)) ?_
    rw [Ideal.mul_le]
    intro x hx y hy
    obtain ⟨c₁, c₂, rfl⟩ := Ideal.mem_span_pair.mp hx
    obtain ⟨d₁, d₂, rfl⟩ := Ideal.mem_span_pair.mp hy
    rw [Ideal.mem_span_pair]
    refine ⟨c₁ * d₁, c₁ * d₂ * K_R ^ n + c₂ * d₁ * K_R + c₂ * d₂ * αbar, ?_⟩
    symm
    calc (c₁ * (K_R ^ n * α) + c₂ * K_R ^ Z) * (d₁ * K_R + d₂ * αbar)
        = (c₁ * d₁) * (K_R ^ (n + 1) * α) +
            (c₁ * d₂ * K_R ^ n) * (α * αbar) +
            (c₂ * d₁ * K_R + c₂ * d₂ * αbar) * K_R ^ Z := by
          rw [pow_succ']; ring
      _ = (c₁ * d₁) * (K_R ^ (n + 1) * α) +
            (c₁ * d₂ * K_R ^ n + c₂ * d₁ * K_R + c₂ * d₂ * αbar) * K_R ^ Z := by
          rw [hprod]; ring

private lemma ideal_pow_mul_span_le {R : Type*} [CommRing R] (α K_R αbar : R) (Z : ℕ)
    (hprod : α * αbar = K_R ^ Z) :
    ∀ n : ℕ, (Ideal.span {K_R, α}) ^ n * Ideal.span {αbar} ≤
      Ideal.span {K_R ^ n * αbar, K_R ^ Z}
  | 0 => by
    rw [pow_zero, one_mul, pow_zero, one_mul]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp)))
  | n + 1 => by
    rw [pow_succ', mul_assoc]
    refine le_trans (Ideal.mul_mono_right (ideal_pow_mul_span_le α K_R αbar Z hprod n)) ?_
    rw [Ideal.mul_le]
    intro x hx y hy
    obtain ⟨c₁, c₂, rfl⟩ := Ideal.mem_span_pair.mp hx
    obtain ⟨d₁, d₂, rfl⟩ := Ideal.mem_span_pair.mp hy
    rw [Ideal.mem_span_pair]
    refine ⟨c₁ * d₁, c₂ * d₁ * K_R ^ n + c₁ * d₂ * K_R + c₂ * d₂ * α, ?_⟩
    symm
    calc (c₁ * K_R + c₂ * α) * (d₁ * (K_R ^ n * αbar) + d₂ * K_R ^ Z)
        = (c₁ * d₁) * (K_R ^ (n + 1) * αbar) +
            (c₂ * d₁ * K_R ^ n) * (α * αbar) +
            (c₁ * d₂ * K_R + c₂ * d₂ * α) * K_R ^ Z := by
          rw [pow_succ']; ring
      _ = (c₁ * d₁) * (K_R ^ (n + 1) * αbar) +
            (c₂ * d₁ * K_R ^ n + c₁ * d₂ * K_R + c₂ * d₂ * α) * K_R ^ Z := by
          rw [hprod]; ring

private lemma toReal_fundOneSol_zpow {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (n : ℤ) :
    Zsqrtd.toReal hD.le ((Pell.fundOneSol D ^ n : Pell.Solution₁ D) : ℤ√D) =
      ((Pell.fundOneX D : ℝ) + (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ)) ^ n := by
  have hD2 : 2 ≤ D := two_le_of_pos_not_isSquare hD hns
  set ε : ℝ := (Pell.fundOneX D : ℝ) + (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ)
  have hε_pos : 0 < ε := by
    have hx := Pell.one_lt_fundOneX hD2 hns
    have hy := Pell.fundOneY_pos hD2 hns
    have hsq : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    dsimp only [ε]
    positivity
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast, coe_solution₁_pow, map_pow, toReal_solution₁ hD.le]
    simp [ε, Pell.fundOneX_def, Pell.fundOneY_def]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have hn_eq : n = -(m : ℤ) := by omega
    rw [hn_eq, zpow_neg, zpow_natCast]
    have hinv : ((Pell.fundOneSol D ^ m)⁻¹ : Pell.Solution₁ D) * (Pell.fundOneSol D ^ m) = 1 :=
      inv_mul_cancel _
    have hmul : Zsqrtd.toReal hD.le (((Pell.fundOneSol D ^ m)⁻¹ : Pell.Solution₁ D) : ℤ√D) *
        ε ^ m = 1 := by
      have hr := congrArg (Zsqrtd.toReal hD.le)
        (congrArg (fun s : Pell.Solution₁ D ↦ (s : ℤ√D)) hinv)
      rw [coe_solution₁_mul, map_mul, coe_solution₁_pow, map_pow] at hr
      have h1 : Zsqrtd.toReal hD.le ((1 : Pell.Solution₁ D) : ℤ√D) = 1 := by
        rw [toReal_solution₁ hD.le, Pell.Solution₁.x_one, Pell.Solution₁.y_one]; simp
      have hf : Zsqrtd.toReal hD.le ((Pell.fundOneSol D : Pell.Solution₁ D) : ℤ√D) = ε := by
        rw [toReal_solution₁ hD.le]; rfl
      rw [h1, hf] at hr
      exact hr
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hmul)

private lemma abs_toReal_ratio_ne_one {D K : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hK1 : 1 < K.natAbs) (hDK : IsCoprime D K) {Z₁ : ℕ} (hZ₁ : 0 < Z₁)
    {z : ℤ√D} (hnorm : z.norm = K ^ Z₁) (hcop : IsCoprime z.re z.im) :
    |Zsqrtd.toReal hD.le z / Zsqrtd.toReal hD.le (star z)| ≠ 1 := by
  intro heq
  have hK0 : K ≠ 0 := fun h ↦ by simp [h] at hK1
  have hnorm_ne : z.norm ≠ 0 := by rw [hnorm]; exact pow_ne_zero _ hK0
  have hprod : Zsqrtd.toReal hD.le z * Zsqrtd.toReal hD.le (star z) = (z.norm : ℝ) := by
    rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj]
    simp
  have hstar_ne : Zsqrtd.toReal hD.le (star z) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact hnorm_ne (Int.cast_eq_zero.mp hprod.symm)
  rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.mpr hstar_ne)] at heq
  rcases abs_eq_abs.mp heq with h | h
  · have him : z.im = 0 := by
      simp only [Zsqrtd.toReal_apply, Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg] at h
      have hsq : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
      have him_r : (z.im : ℝ) = 0 := by nlinarith
      exact_mod_cast him_r
    rw [him] at hcop
    have hu : IsUnit z.re := isCoprime_zero_right.mp hcop
    have hnorm1 : z.norm = 1 := by
      rw [Zsqrtd.norm_def, him]
      rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [h1] <;> ring
    rw [hnorm1] at hnorm
    have hnat : (K ^ Z₁).natAbs = 1 := by rw [← hnorm]; rfl
    rw [Int.natAbs_pow] at hnat
    have : 1 < K.natAbs ^ Z₁ := one_lt_pow₀ hK1 hZ₁.ne'
    omega
  · have hre : z.re = 0 := by
      simp only [Zsqrtd.toReal_apply, Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg] at h
      have hre_r : (z.re : ℝ) = 0 := by linarith
      exact_mod_cast hre_r
    rw [hre] at hcop
    have hu : IsUnit z.im := isCoprime_zero_left.mp hcop
    have hnormD : z.norm = -D := by
      rw [Zsqrtd.norm_def, hre]
      rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [h1] <;> ring
    have hdvd : D ∣ K ^ Z₁ := ⟨-1, by linarith⟩
    have hDKZ : IsCoprime D (K ^ Z₁) := hDK.pow_right
    have hD1 : IsUnit D := hDKZ.isUnit_of_dvd' dvd_rfl hdvd
    have hD2 : 2 ≤ D := two_le_of_pos_not_isSquare hD hns
    rcases Int.isUnit_iff.mp hD1 with h1 | h1 <;> omega

private lemma abs_toReal_ratio_ne_eps {D K : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hKodd : Odd K) (hK1 : 1 < K.natAbs) (hDK : IsCoprime D K) {Z₁ : ℕ} (hZ₁ : 0 < Z₁)
    {w : ℤ√D} (hnorm : w.norm = K ^ Z₁) (hcop : IsCoprime w.re w.im) :
    |Zsqrtd.toReal hD.le w / Zsqrtd.toReal hD.le (star w)| ≠
      (Pell.fundOneX D : ℝ) + (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ) := by
  intro heq
  have hD2 : 2 ≤ D := two_le_of_pos_not_isSquare hD hns
  set f := Pell.fundOneSol D
  set ε : ℝ := (Pell.fundOneX D : ℝ) + (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ)
  have hε_pos : 0 < ε := by
    have hx := Pell.one_lt_fundOneX hD2 hns
    have hy := Pell.fundOneY_pos hD2 hns
    have hsq : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    dsimp only [ε]; positivity
  have hε_eq : Zsqrtd.toReal hD.le (f : ℤ√D) = ε := by
    rw [toReal_solution₁ hD.le]; rfl
  have hK0 : K ≠ 0 := fun h ↦ by simp [h] at hK1
  have hnorm_ne : w.norm ≠ 0 := by rw [hnorm]; exact pow_ne_zero _ hK0
  have hprod : Zsqrtd.toReal hD.le w * Zsqrtd.toReal hD.le (star w) = (w.norm : ℝ) := by
    rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj]; simp
  have hstar_ne : Zsqrtd.toReal hD.le (star w) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; exact hnorm_ne (Int.cast_eq_zero.mp hprod.symm)
  have hinj : Function.Injective (Zsqrtd.toReal hD.le) :=
    Zsqrtd.toReal_injective hD.le fun n hn ↦ hns ⟨n, hn⟩
  have hdiv : Zsqrtd.toReal hD.le w / Zsqrtd.toReal hD.le (star w) = ε ∨
      Zsqrtd.toReal hD.le w / Zsqrtd.toReal hD.le (star w) = -ε := by
    rcases abs_cases (Zsqrtd.toReal hD.le w / Zsqrtd.toReal hD.le (star w)) with
      ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hsq_eq : w ^ 2 = ((K ^ Z₁ : ℤ) : ℤ√D) * (f : ℤ√D) ∨
      w ^ 2 = -(((K ^ Z₁ : ℤ) : ℤ√D) * (f : ℤ√D)) := by
    rcases hdiv with h | h
    · have hw : Zsqrtd.toReal hD.le w = Zsqrtd.toReal hD.le ((f : ℤ√D) * star w) := by
        rw [map_mul, hε_eq]; exact (div_eq_iff hstar_ne).mp h
      have hwz : w = (f : ℤ√D) * star w := hinj hw
      left
      calc w ^ 2 = w * w := sq w
        _ = (f : ℤ√D) * star w * w := by nth_rw 1 [hwz]
        _ = (w * star w) * (f : ℤ√D) := by ring
        _ = ((K ^ Z₁ : ℤ) : ℤ√D) * (f : ℤ√D) := by rw [← Zsqrtd.norm_eq_mul_conj, hnorm]
    · have hw : Zsqrtd.toReal hD.le w = Zsqrtd.toReal hD.le (-((f : ℤ√D) * star w)) := by
        rw [map_neg, map_mul, hε_eq]
        have := (div_eq_iff hstar_ne).mp h
        linarith
      have hwz : w = -((f : ℤ√D) * star w) := hinj hw
      right
      calc w ^ 2 = w * w := sq w
        _ = -((f : ℤ√D) * star w) * w := by nth_rw 1 [hwz]
        _ = -((w * star w) * (f : ℤ√D)) := by ring
        _ = -(((K ^ Z₁ : ℤ) : ℤ√D) * (f : ℤ√D)) := by rw [← Zsqrtd.norm_eq_mul_conj, hnorm]
  have hdvd_2ab : K ^ Z₁ ∣ 2 * w.re * w.im := by
    rcases hsq_eq with h | h
    · have him := congrArg Zsqrtd.im h
      simp only [sq, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul,
        add_zero] at him
      exact ⟨(f : ℤ√D).im, by linarith⟩
    · have him := congrArg Zsqrtd.im h
      simp only [sq, Zsqrtd.im_neg, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
        zero_mul, add_zero] at him
      exact ⟨-(f : ℤ√D).im, by linarith⟩
  have hKZ_2 : IsCoprime (K ^ Z₁) 2 := by
    obtain ⟨k, rfl⟩ := hKodd
    exact IsCoprime.pow_left ⟨1, -k, by ring⟩
  have hKZ_re : IsCoprime (K ^ Z₁) w.re := by
    set d : ℤ := (Int.gcd (K ^ Z₁) w.re : ℤ)
    have hdK : d ∣ K ^ Z₁ := Int.gcd_dvd_left _ _
    have hdre : d ∣ w.re := Int.gcd_dvd_right _ _
    have hdDY2 : d ∣ D * w.im ^ 2 := by
      have h : D * w.im ^ 2 = w.re ^ 2 - K ^ Z₁ := by
        rw [← hnorm, Zsqrtd.norm_def]; ring
      rw [h]
      exact dvd_sub (dvd_pow hdre two_ne_zero) hdK
    have hdY2 : d ∣ w.im ^ 2 := by
      obtain ⟨u, v, huv⟩ := hDK.pow_right (n := Z₁)
      have h1 : w.im ^ 2 = u * (D * w.im ^ 2) + (v * w.im ^ 2) * (K ^ Z₁) := by
        calc w.im ^ 2 = (u * D + v * K ^ Z₁) * w.im ^ 2 := by rw [huv, one_mul]
          _ = u * (D * w.im ^ 2) + (v * w.im ^ 2) * (K ^ Z₁) := by ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_right hdDY2 u) (dvd_mul_of_dvd_right hdK _)
    have hd1 : d ∣ 1 := isCoprime_dvd (hcop.pow_right (n := 2)) hdre hdY2
    have hle : d ≤ 1 := Int.le_of_dvd zero_lt_one hd1
    have hpos : 0 < Int.gcd (K ^ Z₁) w.re := by
      by_contra h0
      have hgz : Int.gcd (K ^ Z₁) w.re = 0 := by omega
      exact pow_ne_zero _ hK0 (Int.gcd_eq_zero_iff.mp hgz).1
    exact isCoprime_int_iff_gcd.mpr (by omega)
  have hKZ_im : IsCoprime (K ^ Z₁) w.im := by
    set d : ℤ := (Int.gcd (K ^ Z₁) w.im : ℤ)
    have hdK : d ∣ K ^ Z₁ := Int.gcd_dvd_left _ _
    have hdim : d ∣ w.im := Int.gcd_dvd_right _ _
    have hdX2 : d ∣ w.re ^ 2 := by
      have h : w.re ^ 2 = K ^ Z₁ + D * w.im ^ 2 := by
        rw [← hnorm, Zsqrtd.norm_def]; ring
      rw [h]
      exact dvd_add hdK (dvd_mul_of_dvd_right (dvd_pow hdim two_ne_zero) D)
    have hd1 : d ∣ 1 := isCoprime_dvd (hcop.pow_left (m := 2)) hdX2 hdim
    have hle : d ≤ 1 := Int.le_of_dvd zero_lt_one hd1
    have hpos : 0 < Int.gcd (K ^ Z₁) w.im := by
      by_contra h0
      have hgz : Int.gcd (K ^ Z₁) w.im = 0 := by omega
      exact pow_ne_zero _ hK0 (Int.gcd_eq_zero_iff.mp hgz).1
    exact isCoprime_int_iff_gcd.mpr (by omega)
  have hKZ_prod : IsCoprime (K ^ Z₁) (2 * w.re * w.im) :=
    (hKZ_2.mul_right hKZ_re).mul_right hKZ_im
  have hu : IsUnit (K ^ Z₁) := hKZ_prod.isUnit_of_dvd' dvd_rfl hdvd_2ab
  have hnat : (K ^ Z₁).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
  rw [Int.natAbs_pow] at hnat
  have : 1 < K.natAbs ^ Z₁ := one_lt_pow₀ hK1 hZ₁.ne'
  omega

private lemma exists_zpow_ratio_interval {ε q : ℝ} (hε1 : 1 < ε) (hq : 0 < q) :
    ∃ n : ℤ, ε⁻¹ ≤ ε ^ (2 * n) * q ∧ ε ^ (2 * n) * q < ε := by
  have hε_pos : 0 < ε := zero_lt_one.trans hε1
  have hlogε : 0 < Real.log ε := Real.log_pos hε1
  refine ⟨Int.ceil ((-1 - Real.log q / Real.log ε) / 2), ?_⟩
  set n : ℤ := Int.ceil ((-1 - Real.log q / Real.log ε) / 2)
  have hle : (-1 - Real.log q / Real.log ε) / 2 ≤ (n : ℝ) := Int.le_ceil _
  have hlt : (n : ℝ) < (-1 - Real.log q / Real.log ε) / 2 + 1 := Int.ceil_lt_add_one _
  have h1 : -Real.log ε ≤ (2 * (n : ℝ)) * Real.log ε + Real.log q := by
    have : -1 ≤ 2 * (n : ℝ) + Real.log q / Real.log ε := by linarith
    calc -Real.log ε = (-1) * Real.log ε := by ring
      _ ≤ (2 * (n : ℝ) + Real.log q / Real.log ε) * Real.log ε :=
        mul_le_mul_of_nonneg_right this hlogε.le
      _ = (2 * (n : ℝ)) * Real.log ε + Real.log q := by field_simp [hlogε.ne']
  have h2 : (2 * (n : ℝ)) * Real.log ε + Real.log q < Real.log ε := by
    have : 2 * (n : ℝ) + Real.log q / Real.log ε < 1 := by linarith
    calc (2 * (n : ℝ)) * Real.log ε + Real.log q
        = (2 * (n : ℝ) + Real.log q / Real.log ε) * Real.log ε := by
          field_simp [hlogε.ne']
      _ < 1 * Real.log ε := mul_lt_mul_of_pos_right this hlogε
      _ = Real.log ε := one_mul _
  have hexp : Real.exp ((2 * (n : ℝ)) * Real.log ε + Real.log q) = ε ^ (2 * n) * q := by
    rw [Real.exp_add, Real.exp_log hq, ← Real.rpow_intCast (x := ε) (n := 2 * n),
      Real.rpow_def_of_pos hε_pos, mul_comm (Real.log ε)]
    push_cast; rfl
  constructor
  · calc ε⁻¹ = Real.exp (-Real.log ε) := by rw [Real.exp_neg, Real.exp_log hε_pos]
      _ ≤ Real.exp ((2 * (n : ℝ)) * Real.log ε + Real.log q) := Real.exp_le_exp.mpr h1
      _ = ε ^ (2 * n) * q := hexp
  · calc ε ^ (2 * n) * q = Real.exp ((2 * (n : ℝ)) * Real.log ε + Real.log q) := hexp.symm
      _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr h2
      _ = ε := Real.exp_log hε_pos

private lemma exists_reduced_factor {D K : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hKodd : Odd K) (hK1 : 1 < K.natAbs) (hDK : IsCoprime D K) {X Y : ℤ} {Z₁ t : ℕ}
    (hXY : IsCoprime X Y) (hZ₁ : 0 < Z₁) (ht : 0 < t) {β v : ℤ√D}
    (hv_norm : v.norm = 1) (hβ_norm : β.norm = K ^ Z₁) (hvβ : v * β ^ t = ⟨X, Y⟩) :
    ∃ X₁ Y₁ : ℕ, ∃ lam : ℤ, ∃ U V : ℤ,
      0 < X₁ ∧ 0 < Y₁ ∧ (lam = 1 ∨ lam = -1) ∧
      ((X₁ : ℤ) ^ 2 - D * (Y₁ : ℤ) ^ 2 = K ^ Z₁) ∧ IsCoprime (X₁ : ℤ) (Y₁ : ℤ) ∧
      1 < |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt (D : ℝ)) /
        ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt (D : ℝ))| ∧
      |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt (D : ℝ)) /
        ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt (D : ℝ))| <
        (Pell.fundOneX D : ℝ) + (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ) ∧
      U ^ 2 - D * V ^ 2 = 1 ∧
      (⟨X, Y⟩ : ℤ√D) = (⟨(X₁ : ℤ), lam * (Y₁ : ℤ)⟩ : ℤ√D) ^ t * ⟨U, V⟩ := by
  have hD2 : 2 ≤ D := two_le_of_pos_not_isSquare hD hns
  have hK0 : K ≠ 0 := fun h ↦ by simp [h] at hK1
  have hKZ₁_ne : K ^ Z₁ ≠ 0 := pow_ne_zero _ hK0
  set f := Pell.fundOneSol D
  set ε : ℝ := (Pell.fundOneX D : ℝ) + (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ)
  have hε1 : 1 < ε := by
    have hx := Pell.one_lt_fundOneX hD2 hns
    have hy := Pell.fundOneY_pos hD2 hns
    have hsq : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    dsimp only [ε]; nlinarith [show (1 : ℝ) < Pell.fundOneX D by exact_mod_cast hx,
      show (0 : ℝ) < Pell.fundOneY D by exact_mod_cast hy]
  have hε_pos : 0 < ε := zero_lt_one.trans hε1
  have hβ_prod : Zsqrtd.toReal hD.le β * Zsqrtd.toReal hD.le (star β) = (β.norm : ℝ) := by
    rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj]; simp
  have hβ_real_ne : Zsqrtd.toReal hD.le β ≠ 0 := by
    intro h0
    rw [h0, zero_mul, hβ_norm] at hβ_prod
    exact hKZ₁_ne (by exact_mod_cast hβ_prod.symm)
  have hβstar_real_ne : Zsqrtd.toReal hD.le (star β) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, hβ_norm] at hβ_prod
    exact hKZ₁_ne (by exact_mod_cast hβ_prod.symm)
  set q : ℝ := |Zsqrtd.toReal hD.le β / Zsqrtd.toReal hD.le (star β)|
  obtain ⟨n, hn_lo, hn_hi⟩ := exists_zpow_ratio_interval hε1
    (abs_pos.mpr (div_ne_zero hβ_real_ne hβstar_real_ne))
  let fn_z : ℤ√D := ((f ^ n : Pell.Solution₁ D) : ℤ√D)
  have hfn_norm : fn_z.norm = 1 := by
    have h := Pell.is_pell_solution_iff_mem_unitary.mpr (f ^ n).property
    rw [Zsqrtd.norm_def]
    linear_combination h
  have hfn_real : Zsqrtd.toReal hD.le fn_z = ε ^ n := toReal_fundOneSol_zpow hD hns n
  have hfnstar_real : Zsqrtd.toReal hD.le (star fn_z) = ε ^ (-n) := by
    have hprod : Zsqrtd.toReal hD.le fn_z * Zsqrtd.toReal hD.le (star fn_z) = 1 := by
      rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, hfn_norm, Int.cast_one, map_one]
    rw [hfn_real] at hprod
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right hprod
  have hfn_inv : ((f ^ (-n) : Pell.Solution₁ D) : ℤ√D) * fn_z = 1 := by
    rw [← coe_solution₁_mul, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
  let γ₀ : ℤ√D := fn_z * β
  have hγ₀_norm : γ₀.norm = K ^ Z₁ := by rw [Zsqrtd.norm_mul, hfn_norm, one_mul, hβ_norm]
  have hγ₀_cop : IsCoprime γ₀.re γ₀.im := by
    have hmul : (v * ((f ^ (-n) : Pell.Solution₁ D) : ℤ√D) ^ t) * γ₀ ^ t = ⟨X, Y⟩ := by
      calc (v * ((f ^ (-n) : Pell.Solution₁ D) : ℤ√D) ^ t) * (fn_z * β) ^ t
          = v * ((((f ^ (-n) : Pell.Solution₁ D) : ℤ√D) * fn_z) ^ t * β ^ t) := by ring
        _ = v * β ^ t := by rw [hfn_inv, one_pow, one_mul]
        _ = ⟨X, Y⟩ := hvβ
    exact isCoprime_of_mul_pow_eq ht hXY hmul
  have hγ₀_ratio :
      |Zsqrtd.toReal hD.le γ₀ / Zsqrtd.toReal hD.le (star γ₀)| = ε ^ (2 * n) * q := by
    have hstar : star γ₀ = star fn_z * star β := by
      dsimp only [γ₀]; rw [mul_comm fn_z β, star_mul, mul_comm]
    rw [map_mul, hstar, map_mul, hfn_real, hfnstar_real, zpow_neg,
      show (ε ^ n * Zsqrtd.toReal hD.le β) / ((ε ^ n)⁻¹ * Zsqrtd.toReal hD.le (star β)) =
        ε ^ (2 * n) * (Zsqrtd.toReal hD.le β / Zsqrtd.toReal hD.le (star β)) by
          rw [show (2 * n : ℤ) = n + n by ring, zpow_add₀ hε_pos.ne']
          field_simp [zpow_ne_zero n hε_pos.ne'],
      abs_mul, abs_of_pos (zpow_pos hε_pos _)]
  have hγ₀_ne1 : |Zsqrtd.toReal hD.le γ₀ / Zsqrtd.toReal hD.le (star γ₀)| ≠ 1 :=
    abs_toReal_ratio_ne_one hD hns hK1 hDK hZ₁ hγ₀_norm hγ₀_cop
  have hγ₀_ne_inv : |Zsqrtd.toReal hD.le γ₀ / Zsqrtd.toReal hD.le (star γ₀)| ≠ ε⁻¹ := by
    intro heq
    apply abs_toReal_ratio_ne_eps hD hns hKodd hK1 hDK hZ₁ (w := star γ₀)
      (by rw [Zsqrtd.norm_conj, hγ₀_norm]) (by simpa using hγ₀_cop.neg_right)
    rw [star_star, ← inv_div, abs_inv, heq, inv_inv]
  have hγ₀_strict : ε⁻¹ < |Zsqrtd.toReal hD.le γ₀ / Zsqrtd.toReal hD.le (star γ₀)| ∧
      |Zsqrtd.toReal hD.le γ₀ / Zsqrtd.toReal hD.le (star γ₀)| < ε := by
    rw [hγ₀_ratio]
    exact ⟨lt_of_le_of_ne hn_lo (by rwa [← hγ₀_ratio, ne_comm]), hn_hi⟩
  have hstep : ∃ lam : ℤ, ∃ γ₁ : ℤ√D, (lam = 1 ∨ lam = -1) ∧
      γ₁.norm = K ^ Z₁ ∧ IsCoprime γ₁.re γ₁.im ∧
      1 < |Zsqrtd.toReal hD.le γ₁ / Zsqrtd.toReal hD.le (star γ₁)| ∧
      |Zsqrtd.toReal hD.le γ₁ / Zsqrtd.toReal hD.le (star γ₁)| < ε ∧
      (if lam = 1 then γ₁ = γ₀ else star γ₁ = γ₀) := by
    rcases lt_or_gt_of_ne hγ₀_ne1 with hlt1 | hgt1
    · refine ⟨-1, star γ₀, Or.inr rfl, by rw [Zsqrtd.norm_conj, hγ₀_norm],
        by simpa using hγ₀_cop.neg_right, ?_, ?_, by simp⟩
      · rw [star_star, ← inv_div, abs_inv]
        refine one_lt_inv_iff₀.mpr ⟨lt_trans (inv_pos.mpr hε_pos) hγ₀_strict.1, hlt1⟩
      · rw [star_star, ← inv_div, abs_inv]
        exact inv_lt_of_inv_lt₀ hε_pos hγ₀_strict.1
    · exact ⟨1, γ₀, Or.inl rfl, hγ₀_norm, hγ₀_cop, hgt1, hγ₀_strict.2, by simp⟩
  obtain ⟨lam, γ₁, hlam, hγ₁_norm, hγ₁_cop, hγ₁_gt, hγ₁_lt, hγ₁_eq⟩ := hstep
  set sgn : ℤ := if 0 ≤ γ₁.re then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
  let γ₂ : ℤ√D := sgn • γ₁
  have hγ₂_ratio : |Zsqrtd.toReal hD.le γ₂ / Zsqrtd.toReal hD.le (star γ₂)| =
      |Zsqrtd.toReal hD.le γ₁ / Zsqrtd.toReal hD.le (star γ₁)| := by
    have h1 : Zsqrtd.toReal hD.le γ₂ = (sgn : ℝ) * Zsqrtd.toReal hD.le γ₁ := by
      simp [γ₂, zsmul_eq_mul, Zsqrtd.toReal_apply]; ring
    have h2 : Zsqrtd.toReal hD.le (star γ₂) = (sgn : ℝ) * Zsqrtd.toReal hD.le (star γ₁) := by
      rcases hsgn with h | h
      · simp [γ₂, h, Zsqrtd.toReal_apply]
      · simp [γ₂, h, Zsqrtd.toReal_apply]; ring
    have hsgn0 : (sgn : ℝ) ≠ 0 := by rcases hsgn with h | h <;> simp [h]
    rw [h1, h2, mul_div_mul_left _ _ hsgn0]
  have hγ₂_re_nonneg : 0 ≤ γ₂.re := by
    dsimp only [γ₂, sgn]; split_ifs with h <;> simp <;> omega
  have hγ₂_re_pos : 0 < γ₂.re := by
    rcases eq_or_lt_of_le hγ₂_re_nonneg with h0 | hpos
    · exfalso
      have hne : Zsqrtd.toReal hD.le (star γ₂) ≠ 0 := fun hz ↦ by
        rw [hz, div_zero, abs_zero] at hγ₂_ratio
        rw [← hγ₂_ratio] at hγ₁_gt
        linarith
      have hratio1 : |Zsqrtd.toReal hD.le γ₂ / Zsqrtd.toReal hD.le (star γ₂)| = 1 := by
        have hst : Zsqrtd.toReal hD.le γ₂ = -Zsqrtd.toReal hD.le (star γ₂) := by
          simp [Zsqrtd.toReal_apply, ← h0]
        rw [hst, neg_div, div_self hne, abs_neg, abs_one]
      rw [hratio1] at hγ₂_ratio; linarith
    · exact hpos
  have hγ₂_im_pos : 0 < γ₂.im := by
    have hgt' : 1 < |Zsqrtd.toReal hD.le γ₂ / Zsqrtd.toReal hD.le (star γ₂)| := by rwa [hγ₂_ratio]
    have hne : Zsqrtd.toReal hD.le (star γ₂) ≠ 0 := fun hz ↦ by
      rw [hz, div_zero, abs_zero] at hgt'; linarith
    rw [abs_div, one_lt_div (abs_pos.mpr hne)] at hgt'
    have hsq := sq_lt_sq.mpr hgt'
    simp only [Zsqrtd.toReal_apply, Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg] at hsq
    have hprod_pos : 0 < (γ₂.re : ℝ) * ((γ₂.im : ℝ) * Real.sqrt (D : ℝ)) := by nlinarith
    have h1 : 0 < (γ₂.im : ℝ) * Real.sqrt (D : ℝ) :=
      pos_of_mul_pos_right hprod_pos (by exact_mod_cast hγ₂_re_pos.le)
    exact_mod_cast pos_of_mul_pos_left h1 (Real.sqrt_nonneg _)
  let X₁ : ℕ := γ₂.re.toNat
  let Y₁ : ℕ := γ₂.im.toNat
  have hX₁_eq : (X₁ : ℤ) = γ₂.re := Int.toNat_of_nonneg hγ₂_re_pos.le
  have hY₁_eq : (Y₁ : ℤ) = γ₂.im := Int.toNat_of_nonneg hγ₂_im_pos.le
  have hγ₂_eq : (⟨(X₁ : ℤ), (Y₁ : ℤ)⟩ : ℤ√D) = γ₂ := Zsqrtd.ext hX₁_eq hY₁_eq
  have hγ_base : (⟨(X₁ : ℤ), lam * (Y₁ : ℤ)⟩ : ℤ√D) = (sgn : ℤ√D) * γ₀ := by
    have hsgn_smul : (sgn • γ₀ : ℤ√D) = (sgn : ℤ√D) * γ₀ := by
      rcases hsgn with h | h <;> simp [h]
    rw [← hsgn_smul]
    rcases hlam with rfl | rfl
    · simp only [one_mul, hγ₂_eq, γ₂]; simp only [ite_true] at hγ₁_eq; rw [hγ₁_eq]
    · simp only [neg_one_mul]
      have hstar_eq : (⟨(X₁ : ℤ), -((Y₁ : ℤ))⟩ : ℤ√D) = star γ₂ :=
        Zsqrtd.ext hX₁_eq (by rw [hY₁_eq]; rfl)
      rw [hstar_eq]
      have hneg1 : ((-1 : ℤ) = 1) = False := by decide
      simp only [hneg1, ite_false] at hγ₁_eq
      rcases hsgn with h | h <;> simp [γ₂, h, hγ₁_eq]
  let w_z : ℤ√D := v * ((sgn : ℤ√D) * ((f ^ (-n) : Pell.Solution₁ D) : ℤ√D)) ^ t
  have hw_norm : w_z.norm = 1 := by
    have hsgn_norm : (sgn : ℤ√D).norm = 1 := by rcases hsgn with h | h <;> simp [h]
    have hfninv_norm : (((f ^ (-n) : Pell.Solution₁ D) : ℤ√D)).norm = 1 := by
      have h := Pell.is_pell_solution_iff_mem_unitary.mpr (f ^ (-n)).property
      rw [Zsqrtd.norm_def]
      linear_combination h
    have hpow_norm : ∀ (z : ℤ√D) (k : ℕ), (z ^ k).norm = z.norm ^ k :=
      fun z k ↦ (Zsqrtd.normMonoidHom (d := D)).map_pow z k
    rw [Zsqrtd.norm_mul, hpow_norm, Zsqrtd.norm_mul, hv_norm, hsgn_norm, hfninv_norm]
    norm_num
  have hw_sq : w_z.re ^ 2 - D * w_z.im ^ 2 = 1 := by
    rw [Zsqrtd.norm_def] at hw_norm; linear_combination hw_norm
  refine ⟨X₁, Y₁, lam, w_z.re, w_z.im, Int.lt_toNat.mpr hγ₂_re_pos,
    Int.lt_toNat.mpr hγ₂_im_pos, hlam, ?_, ?_, ?_, ?_, hw_sq, ?_⟩
  · have hnorm_x1y1 : (⟨(X₁ : ℤ), (Y₁ : ℤ)⟩ : ℤ√D).norm = K ^ Z₁ := by
      rw [hγ₂_eq]; rcases hsgn with h | h <;> simp [γ₂, h, hγ₁_norm]
    rw [Zsqrtd.norm_def] at hnorm_x1y1; linear_combination hnorm_x1y1
  · rw [hX₁_eq, hY₁_eq]
    rcases hsgn with h | h
    · simpa [γ₂, h] using hγ₁_cop
    · simpa [γ₂, h] using hγ₁_cop.neg_left.neg_right
  · have h1 := hγ₁_gt
    rw [← hγ₂_ratio, ← hγ₂_eq, Zsqrtd.toReal_apply, Zsqrtd.toReal_apply] at h1
    simp only [Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h1
    exact h1
  · have h2 := hγ₁_lt
    rw [← hγ₂_ratio, ← hγ₂_eq, Zsqrtd.toReal_apply, Zsqrtd.toReal_apply] at h2
    simp only [Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h2
    exact h2
  · rw [hγ_base]
    have hsgn_sq : (sgn : ℤ√D) * (sgn : ℤ√D) = 1 := by rcases hsgn with h | h <;> simp [h]
    calc (⟨X, Y⟩ : ℤ√D) = v * β ^ t := hvβ.symm
      _ = v * ((((sgn : ℤ√D) * ((f ^ (-n) : Pell.Solution₁ D) : ℤ√D)) *
            ((sgn : ℤ√D) * fn_z)) * β) ^ t := by
          have hid : ((sgn : ℤ√D) * ((f ^ (-n) : Pell.Solution₁ D) : ℤ√D)) *
              ((sgn : ℤ√D) * fn_z) = 1 := by
            calc ((sgn : ℤ√D) * ((f ^ (-n) : Pell.Solution₁ D) : ℤ√D)) * ((sgn : ℤ√D) * fn_z)
                = ((sgn : ℤ√D) * (sgn : ℤ√D)) *
                    (((f ^ (-n) : Pell.Solution₁ D) : ℤ√D) * fn_z) := by ring
              _ = 1 := by rw [hsgn_sq, hfn_inv, mul_one]
          rw [hid, one_mul]
      _ = ((sgn : ℤ√D) * γ₀) ^ t * w_z := by dsimp only [γ₀, w_z]; ring

private lemma invertible_ideal_pow_eq_span {R : Type*} [CommRing R]
    (Q : Type*) [Field Q] [Algebra R Q] [IsFractionRing R Q]
    (α αbar K_R : R) (Z : ℕ) (hZ : 0 < Z) (hprod : α * αbar = K_R ^ Z)
    (a b : R) (hab : a * K_R + b * (α + αbar) = 1) (hKQ : algebraMap R Q K_R ≠ 0) :
    ∃ JF : (FractionalIdeal (nonZeroDivisors R) Q)ˣ,
      (JF : FractionalIdeal (nonZeroDivisors R) Q) =
        ((Ideal.span {K_R, α} : Ideal R) : FractionalIdeal (nonZeroDivisors R) Q) ∧
      (JF ^ Z : FractionalIdeal (nonZeroDivisors R) Q) =
        FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R Q α) := by
  let J : Ideal R := Ideal.span {K_R, α}
  let J' : Ideal R := Ideal.span {K_R, αbar}
  have hJJ' : J * J' = Ideal.span {K_R} := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨c₁, c₂, rfl⟩ := Ideal.mem_span_pair.mp hx
      obtain ⟨d₁, d₂, rfl⟩ := Ideal.mem_span_pair.mp hy
      rw [Ideal.mem_span_singleton]
      obtain ⟨Z', hZ'⟩ := Nat.exists_eq_succ_of_ne_zero hZ.ne'
      refine ⟨c₁ * d₁ * K_R + c₁ * d₂ * αbar + c₂ * d₁ * α + c₂ * d₂ * K_R ^ Z', ?_⟩
      calc (c₁ * K_R + c₂ * α) * (d₁ * K_R + d₂ * αbar)
          = (c₁ * d₁ * K_R + c₁ * d₂ * αbar + c₂ * d₁ * α) * K_R +
              c₂ * d₂ * (α * αbar) := by ring
        _ = K_R * (c₁ * d₁ * K_R + c₁ * d₂ * αbar + c₂ * d₁ * α + c₂ * d₂ * K_R ^ Z') := by
          rw [hprod, hZ', pow_succ']; ring
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : K_R * K_R ∈ J * J' :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h2 : K_R * αbar ∈ J * J' :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h3 : K_R * α ∈ J * J' := by
        convert Ideal.mul_mem_mul (Ideal.subset_span (by simp) : α ∈ J)
          (Ideal.subset_span (by simp) : K_R ∈ J') using 1
        ring
      have hsum : K_R * (α + αbar) ∈ J * J' := by
        rw [mul_add]; exact Ideal.add_mem _ h3 h2
      have hK_eq : a * (K_R * K_R) + b * (K_R * (α + αbar)) = K_R := by
        calc a * (K_R * K_R) + b * (K_R * (α + αbar))
            = (a * K_R + b * (α + αbar)) * K_R := by ring
          _ = K_R := by rw [hab, one_mul]
      rw [← hK_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ hsum)
  have hle1 : Ideal.span {α} * J' ^ Z ≤ Ideal.span {K_R ^ Z} := by
    refine le_trans (span_mul_ideal_pow_le α K_R αbar Z hprod Z) ?_
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨α, rfl⟩
    · exact Ideal.subset_span rfl
  have hle2 : J ^ Z * Ideal.span {αbar} ≤ Ideal.span {K_R ^ Z} := by
    refine le_trans (ideal_pow_mul_span_le α K_R αbar Z hprod Z) ?_
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨αbar, rfl⟩
    · exact Ideal.subset_span rfl
  let spanS : Q →*₀ FractionalIdeal (nonZeroDivisors R) Q :=
    FractionalIdeal.spanSingleton (nonZeroDivisors R)
  let Jf : FractionalIdeal (nonZeroDivisors R) Q := (J : FractionalIdeal _ Q)
  let J'f : FractionalIdeal (nonZeroDivisors R) Q := (J' : FractionalIdeal _ Q)
  have hKZQ : algebraMap R Q K_R ^ Z ≠ 0 := pow_ne_zero _ hKQ
  have hprodQ : algebraMap R Q α * algebraMap R Q αbar = algebraMap R Q K_R ^ Z := by
    rw [← map_mul, hprod, map_pow]
  have hαbar0 : algebraMap R Q αbar ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hprodQ; exact hKZQ hprodQ.symm
  have hJJ'_frac : Jf * J'f = spanS (algebraMap R Q K_R) := by
    rw [← FractionalIdeal.coeIdeal_mul, hJJ', FractionalIdeal.coeIdeal_span_singleton]
  have hJ_unit : IsUnit Jf := by
    refine IsUnit.of_mul_eq_one (J'f * spanS (algebraMap R Q K_R)⁻¹) ?_
    rw [← mul_assoc, hJJ'_frac, ← map_mul spanS, mul_inv_cancel₀ hKQ, map_one]
  refine ⟨hJ_unit.unit, rfl, ?_⟩
  change Jf ^ Z = spanS (algebraMap R Q α)
  have h1 : spanS (algebraMap R Q α) * J'f ^ Z ≤ spanS (algebraMap R Q K_R ^ Z) := by
    have hcoe := (FractionalIdeal.coeIdeal_le_coeIdeal Q).mpr hle1
    simpa only [J'f, spanS, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow,
      FractionalIdeal.coeIdeal_span_singleton, map_pow] using hcoe
  have h2 : Jf ^ Z * spanS (algebraMap R Q αbar) ≤ spanS (algebraMap R Q K_R ^ Z) := by
    have hcoe := (FractionalIdeal.coeIdeal_le_coeIdeal Q).mpr hle2
    simpa only [Jf, spanS, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow,
      FractionalIdeal.coeIdeal_span_singleton, map_pow] using hcoe
  have hle_left : spanS (algebraMap R Q α) ≤ Jf ^ Z := by
    have hm := frac_mul_le_mul_right (K := Jf ^ Z * spanS (algebraMap R Q K_R ^ Z)⁻¹) h1
    have hJJ'_Z : J'f ^ Z * Jf ^ Z = spanS (algebraMap R Q K_R ^ Z) := by
      rw [← mul_pow, mul_comm J'f Jf, hJJ'_frac, ← map_pow spanS]
    calc spanS (algebraMap R Q α)
        = spanS (algebraMap R Q α) *
            (spanS (algebraMap R Q K_R ^ Z) * spanS (algebraMap R Q K_R ^ Z)⁻¹) := by
          rw [← map_mul spanS, mul_inv_cancel₀ hKZQ, map_one, mul_one]
      _ = (spanS (algebraMap R Q α) * J'f ^ Z) *
            (Jf ^ Z * spanS (algebraMap R Q K_R ^ Z)⁻¹) := by
          rw [← hJJ'_Z]; ring
      _ ≤ spanS (algebraMap R Q K_R ^ Z) * (Jf ^ Z * spanS (algebraMap R Q K_R ^ Z)⁻¹) := hm
      _ = Jf ^ Z := by
          rw [mul_left_comm, ← map_mul spanS, mul_inv_cancel₀ hKZQ, map_one, mul_one]
  have hle_right : Jf ^ Z ≤ spanS (algebraMap R Q α) := by
    have hm := frac_mul_le_mul_right (K := spanS (algebraMap R Q αbar)⁻¹) h2
    calc Jf ^ Z
        = Jf ^ Z * (spanS (algebraMap R Q αbar) * spanS (algebraMap R Q αbar)⁻¹) := by
          rw [← map_mul spanS, mul_inv_cancel₀ hαbar0, map_one, mul_one]
      _ = (Jf ^ Z * spanS (algebraMap R Q αbar)) * spanS (algebraMap R Q αbar)⁻¹ := by ring
      _ ≤ spanS (algebraMap R Q K_R ^ Z) * spanS (algebraMap R Q αbar)⁻¹ := hm
      _ = spanS (algebraMap R Q α) := by
          rw [← hprodQ, map_mul spanS, mul_assoc, ← map_mul spanS,
            mul_inv_cancel₀ hαbar0, map_one, mul_one]
  exact le_antisymm hle_right hle_left

private lemma narrowPic_factor_ideal {Q : Type*} [Field Q] [NumberField Q]
    (hQ : Module.finrank ℚ Q = 2) (O : TauCeti.GlobalNumberFields.NumberFieldOrder Q)
    {D K : ℤ} (hD : 0 < D) (hK0 : K ≠ 0) {Z : ℕ} (hZ : 0 < Z)
    {α sqrt_O : O.toSubalgebra}
    (hα_norm : Algebra.norm ℚ (α : Q) = (K : ℚ) ^ Z)
    (hsqrt_norm : Algebra.norm ℚ (sqrt_O : Q) = (-D : ℚ))
    (JF : (FractionalIdeal (nonZeroDivisors O.toSubalgebra) Q)ˣ)
    (J_id : Ideal O.toSubalgebra)
    (hJF_eq : (JF : FractionalIdeal (nonZeroDivisors O.toSubalgebra) Q) =
      (J_id : FractionalIdeal (nonZeroDivisors O.toSubalgebra) Q))
    (hJF_Z_span : (JF ^ Z : FractionalIdeal (nonZeroDivisors O.toSubalgebra) Q) =
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (α : Q)) :
    ∃ Z₁ t : ℕ, ∃ x_O : O.toSubalgebra, ∃ u : O.toSubalgebraˣ,
      0 < Z₁ ∧ 0 < t ∧ Z = Z₁ * t ∧
      Z₁ ∣ Nat.card (TauCeti.GlobalNumberFields.NarrowPic O) ∧
      (0 < K ^ Z₁ → 0 < Algebra.norm ℚ (x_O : Q)) ∧
      (K ^ Z₁ < 0 → Algebra.norm ℚ (x_O : Q) < 0) ∧
      (u : O.toSubalgebra) * x_O ^ t = α := by
  have hα0 : (α : Q) ≠ 0 := by
    intro h0
    have h1 : Algebra.norm ℚ (α : Q) = 0 := by rw [h0, Algebra.norm_zero]
    rw [hα_norm] at h1
    exact pow_ne_zero Z (Int.cast_ne_zero.mpr hK0) h1
  let α_u : Qˣ := Units.mk0 (α : Q) hα0
  have hJF_Z_unit : JF ^ Z = toPrincipalIdeal O.toSubalgebra Q α_u := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, coe_toPrincipalIdeal, hJF_Z_span]
    rfl
  have hsqrt0 : (sqrt_O : Q) ≠ 0 := fun h0 ↦ by
    rw [h0, Algebra.norm_zero] at hsqrt_norm
    have : D = 0 := Int.cast_injective (by linarith : (D : ℚ) = 0)
    omega
  let sqrt_u : Qˣ := Units.mk0 (sqrt_O : Q) hsqrt0
  let c : TauCeti.GlobalNumberFields.NarrowPic O :=
    (if 0 < K then 1 else TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal O sqrt_u) *
      TauCeti.GlobalNumberFields.NarrowPic.mk O JF
  have hcZ : c ^ Z = 1 := by
    rw [mul_pow, ← map_pow (TauCeti.GlobalNumberFields.NarrowPic.mk O), hJF_Z_unit,
      ← TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_apply]
    by_cases hKp : 0 < K
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hKp h), one_pow, one_mul]
      refine TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_eq_one_of_norm_pos O hQ ?_
      change 0 < Algebra.norm ℚ (α : Q)
      rw [hα_norm]; positivity
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hKp)]
      have hKn : K < 0 := lt_of_le_of_ne (not_lt.mp hKp) hK0
      rcases Nat.even_or_odd Z with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm2 : Z = 2 * m := by omega
        rw [hm2, pow_mul, TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_sq, one_pow, one_mul]
        refine TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_eq_one_of_norm_pos O hQ ?_
        change 0 < Algebra.norm ℚ (α : Q)
        rw [hα_norm, hm2, pow_mul]
        exact pow_pos (sq_pos_of_neg (by exact_mod_cast hKn)) m
      · have hm2 : Z = 2 * m + 1 := hm
        rw [hm2, pow_add, pow_mul, TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_sq, one_pow,
          one_mul, pow_one, ← map_mul]
        refine TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_eq_one_of_norm_pos O hQ ?_
        rw [Units.val_mul, map_mul, show (sqrt_u : Q) = (sqrt_O : Q) from rfl,
          show (α_u : Q) = (α : Q) from rfl, hsqrt_norm, hα_norm]
        have hKZ_neg : (K : ℚ) ^ Z < 0 := by
          rw [hm2]
          exact Odd.pow_neg ⟨m, rfl⟩ (by exact_mod_cast hKn)
        nlinarith [show (0 : ℚ) < D from by exact_mod_cast hD]
  set Z₁ : ℕ := orderOf c
  have hZ₁_pos : 0 < Z₁ := orderOf_pos c
  have hZ₁_dvd_Z : Z₁ ∣ Z := orderOf_dvd_of_pow_eq_one hcZ
  have hZ₁_dvd_card : Z₁ ∣ Nat.card (TauCeti.GlobalNumberFields.NarrowPic O) := by
    let _ : Fintype (TauCeti.GlobalNumberFields.NarrowPic O) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hcZ₁ : c ^ Z₁ = 1 := pow_orderOf_eq_one c
  have hKZ₁_ne : K ^ Z₁ ≠ 0 := pow_ne_zero _ hK0
  have hx_exists : ∃ x : Qˣ,
      ((0 < K ^ Z₁ → 0 < Algebra.norm ℚ (x : Q)) ∧
       (K ^ Z₁ < 0 → Algebra.norm ℚ (x : Q) < 0)) ∧
      toPrincipalIdeal O.toSubalgebra Q x = JF ^ Z₁ := by
    rcases lt_or_gt_of_ne hKZ₁_ne with hneg | hpos
    · have hKn : K < 0 := by
        by_contra hKp
        exact hneg.not_ge (pow_nonneg (not_lt.mp hKp) _)
      have hZ₁odd : Odd Z₁ := by
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        obtain ⟨m, hm⟩ := hev
        exact hneg.not_ge (by rw [show Z₁ = 2 * m by omega, pow_mul]; positivity)
      have hif : (if 0 < K then 1 else
          TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal O sqrt_u) ^ Z₁ =
          TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal O sqrt_u := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hKn.not_gt)]
        obtain ⟨m, hm⟩ := hZ₁odd
        rw [hm, pow_add, pow_mul, TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_sq, one_pow,
          one_mul, pow_one]
      rw [mul_pow, hif, ← map_pow (TauCeti.GlobalNumberFields.NarrowPic.mk O)] at hcZ₁
      have hmk_eq : TauCeti.GlobalNumberFields.NarrowPic.mk O (JF ^ Z₁) =
          TauCeti.GlobalNumberFields.NarrowPic.mk O
            (toPrincipalIdeal O.toSubalgebra Q sqrt_u) := by
        rw [← TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_apply]
        calc TauCeti.GlobalNumberFields.NarrowPic.mk O (JF ^ Z₁)
            = (TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal O sqrt_u) ^ 2 *
                TauCeti.GlobalNumberFields.NarrowPic.mk O (JF ^ Z₁) := by
              rw [TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_sq, one_mul]
          _ = TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal O sqrt_u *
                (TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal O sqrt_u *
                  TauCeti.GlobalNumberFields.NarrowPic.mk O (JF ^ Z₁)) := by
              rw [sq, mul_assoc]
          _ = TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal O sqrt_u := by
              rw [hcZ₁, mul_one]
      obtain ⟨y, hy_pos, hy_eq⟩ :=
        (TauCeti.GlobalNumberFields.NarrowPic.mk_eq_mk_iff_exists_norm_pos O hQ).mp hmk_eq
      refine ⟨sqrt_u * y⁻¹, ⟨fun h ↦ absurd h hneg.not_gt, fun _ ↦ ?_⟩, ?_⟩
      · have hy_inv_pos : 0 < Algebra.norm ℚ ((y⁻¹ : Qˣ) : Q) := by
          have h1 : Algebra.norm ℚ (y : Q) * Algebra.norm ℚ ((y⁻¹ : Qˣ) : Q) = 1 := by
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          nlinarith
        rw [Units.val_mul, map_mul, show (sqrt_u : Q) = (sqrt_O : Q) from rfl, hsqrt_norm]
        exact mul_neg_of_neg_of_pos (by exact_mod_cast (by omega : -D < 0)) hy_inv_pos
      · rw [map_mul, map_inv, ← hy_eq, mul_assoc, mul_inv_cancel, mul_one]
    · have hif : (if 0 < K then 1 else
          TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal O sqrt_u) ^ Z₁ = 1 := by
        split_ifs with hKp
        · exact one_pow Z₁
        · have hKn : K < 0 := lt_of_le_of_ne (not_lt.mp hKp) hK0
          have hZ₁even : Even Z₁ := by
            by_contra hodd
            rw [Nat.not_even_iff_odd] at hodd
            exact absurd hpos (not_lt_of_ge (Odd.pow_nonpos hodd hKn.le))
          obtain ⟨m, hm⟩ := hZ₁even
          rw [show Z₁ = 2 * m by omega, pow_mul,
            TauCeti.GlobalNumberFields.NarrowPic.mkPrincipal_sq, one_pow]
      rw [mul_pow, hif, one_mul, ← map_pow (TauCeti.GlobalNumberFields.NarrowPic.mk O),
        TauCeti.GlobalNumberFields.NarrowPic.mk_eq_one_iff] at hcZ₁
      obtain ⟨x, hx_pos, hx_eq⟩ := (O.mem_narrowPrincipal_iff_exists_norm_pos hQ).mp hcZ₁
      exact ⟨x, ⟨fun _ ↦ hx_pos, fun h ↦ absurd h hpos.not_gt⟩, hx_eq⟩
  obtain ⟨x, ⟨hx_pos_imp, hx_neg_imp⟩, hx_ideal⟩ := hx_exists
  have hx_mem_O : (x : Q) ∈ O.toSubalgebra := by
    have hmem : (x : Q) ∈ ((J_id ^ Z₁ : Ideal O.toSubalgebra) :
        FractionalIdeal (nonZeroDivisors O.toSubalgebra) Q) := by
      have h1 : (x : Q) ∈ (toPrincipalIdeal O.toSubalgebra Q x :
          FractionalIdeal (nonZeroDivisors O.toSubalgebra) Q) := by
        rw [coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
      have h2 : (toPrincipalIdeal O.toSubalgebra Q x :
          FractionalIdeal (nonZeroDivisors O.toSubalgebra) Q) =
          ((J_id ^ Z₁ : Ideal O.toSubalgebra) :
            FractionalIdeal (nonZeroDivisors O.toSubalgebra) Q) := by
        have hx_val := congrArg Units.val hx_ideal
        rw [hx_val, Units.val_pow_eq_pow_val, hJF_eq, FractionalIdeal.coeIdeal_pow]
      rwa [h2] at h1
    obtain ⟨x_O, _, hx_O⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
    rw [← hx_O]; exact x_O.property
  let x_O : O.toSubalgebra := ⟨(x : Q), hx_mem_O⟩
  obtain ⟨t, ht_eq⟩ := hZ₁_dvd_Z
  have ht_pos : 0 < t := by
    by_contra ht0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht_eq; omega
  have hx_t_ideal : toPrincipalIdeal O.toSubalgebra Q (x ^ t) =
      toPrincipalIdeal O.toSubalgebra Q α_u := by
    rw [map_pow, hx_ideal, ← pow_mul, ← ht_eq, hJF_Z_unit]
  have hspan_eq : FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) ((x : Q) ^ t) =
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (α : Q) := by
    have h1 := congrArg (fun v : O.invertibleProperFractionalIdeals ↦
      (v : FractionalIdeal (nonZeroDivisors O.toSubalgebra) Q)) hx_t_ideal
    rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, Units.val_pow_eq_pow_val,
      Units.val_mk0] at h1
    exact h1
  obtain ⟨u, hu_eq⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan_eq
  have hu_mul : (u : O.toSubalgebra) * x_O ^ t = α := by
    apply Subtype.ext
    change ((u : O.toSubalgebra) : Q) * (x : Q) ^ t = (α : Q)
    rw [← Subalgebra.algebraMap_apply, ← Algebra.smul_def, ← Units.smul_def]
    exact hu_eq
  exact ⟨Z₁, t, x_O, u, hZ₁_pos, ht_pos, ht_eq, hZ₁_dvd_card, hx_pos_imp, hx_neg_imp, hu_mul⟩

private lemma exists_narrowPic_factor {D K : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hKodd : Odd K) (hK1 : 1 < K.natAbs) (hDK : IsCoprime D K) {X Y : ℤ} {Z : ℕ}
    (hXY : IsCoprime X Y) (hZ : 0 < Z) (hsol : X ^ 2 - D * Y ^ 2 = K ^ Z) :
    ∃ Z₁ t : ℕ, ∃ β v : ℤ√D,
      0 < Z₁ ∧ 0 < t ∧ Z = Z₁ * t ∧ Z₁ ∣ properClassNumber D ∧
      v.norm = 1 ∧ β.norm = K ^ Z₁ ∧ v * β ^ t = ⟨X, Y⟩ := by
  have hK0 : K ≠ 0 := fun h ↦ by simp [h] at hK1
  have h4D : (4 * D) % 4 = 0 ∨ (4 * D) % 4 = 1 := Or.inl (Int.mul_emod_right 4 D)
  have h4Dns : Fact (¬ IsSquare (4 * D)) := ⟨fun h4 ↦ hns (isSquare_four_mul_iff.mp h4)⟩
  let Q := QuadraticAlgebra ℚ ((4 * D : ℤ) : ℚ) 0
  let O := TauCeti.QuadraticOrder.numberFieldOrder (4 * D) h4D
  have hQ : Module.finrank ℚ Q = 2 := QuadraticAlgebra.finrank_eq_two _ _
  let eO : TauCeti.QuadraticOrder.toSubalgebra (4 * D) h4D ≃ₐ[ℤ] O.toSubalgebra :=
    Subalgebra.equivOfEq _ _
      (TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra (4 * D) h4D).symm
  let e : ℤ√D ≃+* O.toSubalgebra := (zsqrtdEquivOrder D).trans eO.toRingEquiv
  have he_norm : ∀ z : ℤ√D, Algebra.norm ℤ (e z) = z.norm := fun z ↦ by
    change Algebra.norm ℤ (eO (zsqrtdEquivOrder D z)) = z.norm
    rw [Algebra.norm_eq_of_algEquiv eO, algebraNorm_zsqrtdEquivOrder]
  have he_normQ : ∀ z : ℤ√D, Algebra.norm ℚ ((e z : O.toSubalgebra) : Q) = (z.norm : ℚ) :=
    fun z ↦ by
      change Algebra.norm ℚ ((eO (zsqrtdEquivOrder D z) : O.toSubalgebra) : Q) = (z.norm : ℚ)
      have hcoe : ((eO (zsqrtdEquivOrder D z) : O.toSubalgebra) : Q) =
          ((zsqrtdEquivOrder D z :
            TauCeti.QuadraticOrder.toSubalgebra (4 * D) h4D) : Q) := rfl
      rw [hcoe, algebraNormRat_zsqrtdEquivOrder]
  let α₀ : ℤ√D := ⟨X, Y⟩
  let α : O.toSubalgebra := e α₀
  let αbar : O.toSubalgebra := e (star α₀)
  let K_O : O.toSubalgebra := (K : O.toSubalgebra)
  have hα_norm_z : α₀.norm = K ^ Z := by rw [Zsqrtd.norm_def]; linarith
  have hα_prod : α * αbar = K_O ^ Z := by
    rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, hα_norm_z, Int.cast_pow, map_pow, map_intCast]
  have hα_sum : α + αbar = ((2 * X : ℤ) : O.toSubalgebra) := by
    rw [← map_add]
    have hsum : α₀ + star α₀ = ((2 * X : ℤ) : ℤ√D) := by ext <;> simp [α₀]; ring
    rw [hsum, map_intCast]
  have hKX : IsCoprime K X := isCoprime_base_of_sol hDK hXY hZ hsol
  have hK2 : IsCoprime K 2 := by obtain ⟨k, rfl⟩ := hKodd; exact ⟨1, -k, by ring⟩
  obtain ⟨a, b, hab⟩ := hK2.mul_right hKX
  have hab_O : (a : O.toSubalgebra) * K_O + (b : O.toSubalgebra) * (α + αbar) = 1 := by
    rw [hα_sum]
    change (a : O.toSubalgebra) * (K : O.toSubalgebra) +
        (b : O.toSubalgebra) * ((2 * X : ℤ) : O.toSubalgebra) = 1
    exact_mod_cast hab
  have hKQ : algebraMap O.toSubalgebra Q K_O ≠ 0 := by
    rw [Subalgebra.algebraMap_apply]
    exact Int.cast_ne_zero.mpr hK0
  obtain ⟨JF, hJF_eq, hJF_Z_span⟩ := invertible_ideal_pow_eq_span Q α αbar K_O Z hZ
    hα_prod (a : O.toSubalgebra) (b : O.toSubalgebra) hab_O hKQ
  have hα_normQ : Algebra.norm ℚ (α : Q) = (K : ℚ) ^ Z := by
    change Algebra.norm ℚ ((e α₀ : O.toSubalgebra) : Q) = (K : ℚ) ^ Z
    rw [he_normQ α₀, hα_norm_z]
    push_cast; rfl
  let sqrt_O : O.toSubalgebra := e ⟨0, 1⟩
  have hsqrt_norm : Algebra.norm ℚ (sqrt_O : Q) = (-D : ℚ) := by
    rw [he_normQ, Zsqrtd.norm_def]; simp
  obtain ⟨Z₁, t, x_O, u, hZ₁_pos, ht_pos, ht_eq, hZ₁_dvd_card, hx_pos_imp, hx_neg_imp,
    hu_mul⟩ :=
    narrowPic_factor_ideal hQ O hD hK0 hZ hα_normQ hsqrt_norm JF (Ideal.span {K_O, α})
      hJF_eq hJF_Z_span
  have hZ₁_dvd_h : Z₁ ∣ properClassNumber D := by
    rwa [properClassNumber_eq_card_narrowPic hD]
  have hKZ₁_ne : K ^ Z₁ ≠ 0 := pow_ne_zero _ hK0
  let β : ℤ√D := e.symm x_O
  let v : ℤ√D := e.symm (u : O.toSubalgebra)
  have hx_eq_e : x_O = e β := (e.apply_symm_apply x_O).symm
  have hu_eq_e : (u : O.toSubalgebra) = e v := (e.apply_symm_apply _).symm
  have hnorm_u_mul : Algebra.norm ℤ (u : O.toSubalgebra) * (Algebra.norm ℤ x_O) ^ t = K ^ Z := by
    have h := congrArg (Algebra.norm ℤ) hu_mul
    rw [map_mul, map_pow] at h
    have hα_Z : Algebra.norm ℤ α = K ^ Z := by
      rw [he_norm, Zsqrtd.norm_def]; linear_combination hsol
    rwa [hα_Z] at h
  have hnorm_x_abs : (Algebra.norm ℤ x_O).natAbs = (K ^ Z₁).natAbs := by
    have hunit : IsUnit (Algebra.norm ℤ (u : O.toSubalgebra)) :=
      u.isUnit.map (Algebra.norm ℤ : O.toSubalgebra →* ℤ)
    have hpow_abs : (Algebra.norm ℤ x_O).natAbs ^ t = (K ^ Z₁).natAbs ^ t := by
      have habs := congrArg Int.natAbs hnorm_u_mul
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.isUnit_iff_natAbs_eq.mp hunit, one_mul,
        ht_eq, pow_mul, Int.natAbs_pow] at habs
      exact habs
    exact Nat.pow_left_injective ht_pos.ne' hpow_abs
  have hnorm_x_O : Algebra.norm ℤ x_O = K ^ Z₁ := by
    have hQnorm : Algebra.norm ℚ (x_O : Q) = (Algebra.norm ℤ x_O : ℚ) := by
      rw [hx_eq_e]
      change Algebra.norm ℚ ((e β : O.toSubalgebra) : Q) = (Algebra.norm ℤ (e β) : ℚ)
      rw [he_normQ β, he_norm β]
    rcases lt_or_gt_of_ne hKZ₁_ne with hneg | hpos
    · have hx_lt : Algebra.norm ℤ x_O < 0 := by exact_mod_cast (hQnorm ▸ hx_neg_imp hneg)
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) hnorm_x_abs
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_neg hx_lt, abs_of_neg hneg] at this
      omega
    · have hx_gt : 0 < Algebra.norm ℤ x_O := by exact_mod_cast (hQnorm ▸ hx_pos_imp hpos)
      have := congrArg (fun n : ℕ ↦ (n : ℤ)) hnorm_x_abs
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hx_gt, abs_of_pos hpos] at this
      exact this
  have hnorm_u : Algebra.norm ℤ (u : O.toSubalgebra) = 1 := by
    rw [hnorm_x_O, ← pow_mul, ← ht_eq] at hnorm_u_mul
    exact mul_right_cancel₀ (pow_ne_zero Z hK0) (hnorm_u_mul.trans (one_mul _).symm)
  have hv_norm : v.norm = 1 := by rw [← he_norm v, ← hu_eq_e]; exact hnorm_u
  have hβ_norm : β.norm = K ^ Z₁ := by rw [← he_norm β, ← hx_eq_e]; exact hnorm_x_O
  have hvβ : v * β ^ t = ⟨X, Y⟩ := by
    have h1 := congrArg e.symm hu_mul
    simpa [v, β, α, α₀] using h1
  exact ⟨Z₁, t, β, v, hZ₁_pos, ht_pos, ht_eq, hZ₁_dvd_h, hv_norm, hβ_norm, hvβ⟩

/-- **Lemma 2.5** (`lem.2.5`, `eq.2.36`, `eq.2.37`): Every primitive solution `(X, Y, Z)` of
$X^2 - D Y^2 = K^Z$ ($Z > 0$, $D > 0$ nonsquare, $K$ odd with $|K| > 1$ and $\gcd(D, K) = 1$)
factors through a reduced primitive solution `(X₁, Y₁, Z₁)` with $Z_1 \mid h^+(4D)$,
`1 < |(X₁ + Y₁ √D)/(X₁ - Y₁ √D)| < U₁ + V₁ √D`, and a unit `(U, V)` of $U^2 - D V^2 = 1$. -/
theorem lemma2_5 {D K : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hKodd : Odd K)
    (hK1 : 1 < K.natAbs) (hDK : IsCoprime D K) {X Y : ℤ} {Z : ℕ}
    (hXY : IsCoprime X Y) (hZ : 0 < Z) (hsol : X ^ 2 - D * Y ^ 2 = K ^ Z) :
    ∃ X₁ Y₁ Z₁ t : ℕ, ∃ lam : ℤ, ∃ U V : ℤ,
      0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧ 0 < t ∧ (lam = 1 ∨ lam = -1) ∧
      Z = Z₁ * t ∧
      ((X₁ : ℤ) ^ 2 - D * (Y₁ : ℤ) ^ 2 = K ^ Z₁) ∧
      IsCoprime (X₁ : ℤ) (Y₁ : ℤ) ∧
      Z₁ ∣ properClassNumber D ∧
      1 < |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt (D : ℝ)) /
        ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt (D : ℝ))| ∧
      |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt (D : ℝ)) /
        ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt (D : ℝ))| <
        (Pell.fundOneX D : ℝ) + (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ) ∧
      U ^ 2 - D * V ^ 2 = 1 ∧
      (⟨X, Y⟩ : ℤ√D) = (⟨(X₁ : ℤ), lam * (Y₁ : ℤ)⟩ : ℤ√D) ^ t * ⟨U, V⟩ ∧
      (X : ℝ) + (Y : ℝ) * Real.sqrt (D : ℝ) =
        ((X₁ : ℝ) + (lam : ℝ) * (Y₁ : ℝ) * Real.sqrt (D : ℝ)) ^ t *
          ((U : ℝ) + (V : ℝ) * Real.sqrt (D : ℝ)) := by
  obtain ⟨Z₁, t, β, v, hZ₁_pos, ht_pos, ht_eq, hZ₁_dvd_h, hv_norm, hβ_norm, hvβ⟩ :=
    exists_narrowPic_factor hD hns hKodd hK1 hDK hXY hZ hsol
  obtain ⟨X₁, Y₁, lam, U, V, hX₁, hY₁, hlam, hsol₁, hcop₁, hlt1, hltε, huv, hrep_z⟩ :=
    exists_reduced_factor hD hns hKodd hK1 hDK hXY hZ₁_pos ht_pos hv_norm hβ_norm hvβ
  refine ⟨X₁, Y₁, Z₁, t, lam, U, V, hX₁, hY₁, hZ₁_pos, ht_pos, hlam, ht_eq, hsol₁, hcop₁,
    hZ₁_dvd_h, hlt1, hltε, huv, hrep_z, ?_⟩
  have hr := congrArg (Zsqrtd.toReal hD.le) hrep_z
  rw [map_mul, map_pow, Zsqrtd.toReal_apply, Zsqrtd.toReal_apply, Zsqrtd.toReal_apply] at hr
  simpa [mul_assoc] using hr

/-- Integer-exponent wrapper for `lemma2_5` matching `Z : ℤ` with `0 < Z`. -/
theorem lemma2_5_int {D K : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (hKodd : Odd K)
    (hK1 : 1 < K.natAbs) (hDK : IsCoprime D K) {X Y Z : ℤ}
    (hXY : IsCoprime X Y) (hZ : 0 < Z) (hsol : X ^ 2 - D * Y ^ 2 = K ^ Z.toNat) :
    ∃ X₁ Y₁ Z₁ t : ℕ, ∃ lam : ℤ, ∃ U V : ℤ,
      0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧ 0 < t ∧ (lam = 1 ∨ lam = -1) ∧
      Z = (Z₁ : ℤ) * (t : ℤ) ∧
      ((X₁ : ℤ) ^ 2 - D * (Y₁ : ℤ) ^ 2 = K ^ Z₁) ∧
      IsCoprime (X₁ : ℤ) (Y₁ : ℤ) ∧
      Z₁ ∣ properClassNumber D ∧
      1 < |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt (D : ℝ)) /
        ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt (D : ℝ))| ∧
      |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt (D : ℝ)) /
        ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt (D : ℝ))| <
        (Pell.fundOneX D : ℝ) + (Pell.fundOneY D : ℝ) * Real.sqrt (D : ℝ) ∧
      U ^ 2 - D * V ^ 2 = 1 ∧
      (⟨X, Y⟩ : ℤ√D) = (⟨(X₁ : ℤ), lam * (Y₁ : ℤ)⟩ : ℤ√D) ^ t * ⟨U, V⟩ ∧
      (X : ℝ) + (Y : ℝ) * Real.sqrt (D : ℝ) =
        ((X₁ : ℝ) + (lam : ℝ) * (Y₁ : ℝ) * Real.sqrt (D : ℝ)) ^ t *
          ((U : ℝ) + (V : ℝ) * Real.sqrt (D : ℝ)) := by
  have hZnat : 0 < Z.toNat := Int.lt_toNat.mpr hZ
  obtain ⟨X₁, Y₁, Z₁, t, lam, U, V, hX₁, hY₁, hZ₁, ht, hlam, hZt, hsol₁, hcop₁, hdvd, h1, h2,
    huv, hz, hr⟩ := lemma2_5 hD hns hKodd hK1 hDK hXY hZnat hsol
  refine ⟨X₁, Y₁, Z₁, t, lam, U, V, hX₁, hY₁, hZ₁, ht, hlam, ?_, hsol₁, hcop₁, hdvd, h1, h2,
    huv, hz, hr⟩
  have hZeq : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZ.le
  rw [← hZeq, hZt, Nat.cast_mul]

end Lemma2_5

section Counterexamples

private lemma not_isSquare_three : ¬ IsSquare (3 : ℤ) := by
  rintro ⟨r, hr⟩
  rcases le_or_gt r 1 with hle | hgt
  · rcases le_or_gt r (-2) with hle2 | hgt2
    · nlinarith
    · interval_cases r <;> omega
  · nlinarith

private lemma not_isSquare_two : ¬ IsSquare (2 : ℤ) := by
  rintro ⟨r, hr⟩
  rcases le_or_gt r 1 with hle | hgt
  · rcases le_or_gt r (-2) with hle2 | hgt2
    · nlinarith
    · interval_cases r <;> omega
  · nlinarith

/-- Explicit evaluation: `wideClassNumber 3 = 1` (since `ℤ[√3]` is the maximal order of `ℚ(√3)`
of discriminant `12 ≤ 15`). -/
theorem wideClassNumber_three : wideClassNumber 3 = 1 := by
  have hns : ¬ IsSquare (3 : ℤ) := not_isSquare_three
  have h4D : (4 * (3 : ℤ)) % 4 = 0 ∨ (4 * (3 : ℤ)) % 4 = 1 := Or.inl rfl
  have h4ns : Fact (¬ IsSquare (4 * (3 : ℤ))) := ⟨fun h4 ↦ hns (isSquare_four_mul_iff.mp h4)⟩
  rw [wideClassNumber_of_not_isSquare 3]
  let Q := QuadraticAlgebra ℚ ((4 * (3 : ℤ) : ℤ) : ℚ) 0
  let O := TauCeti.QuadraticOrder.numberFieldOrder (4 * (3 : ℤ)) h4D
  have hfin : Module.finrank ℚ Q = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc_eq : (12 : ℤ) = (O.index : ℤ) ^ 2 * NumberField.discr Q := by
    have hd := O.discr_eq_index_sq_mul
    rw [TauCeti.QuadraticOrder.numberFieldOrder_discr] at hd
    exact hd
  have hidx_pos : (0 : ℤ) < (O.index : ℤ) ^ 2 :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero O.index_ne_zero) 2
  have hdisc_pos : 0 < NumberField.discr Q := by nlinarith
  have hdisc_le : (NumberField.discr Q).natAbs ≤ 15 := by
    have h1 : NumberField.discr Q ≤ 12 := by nlinarith
    omega
  have hcx : NumberField.InfinitePlace.nrComplexPlaces Q = 0 :=
    NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr hdisc_pos (by omega)
  have hpid : IsPrincipalIdealRing (NumberField.RingOfIntegers Q) :=
    open TauCeti.NumberField in
    isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen
      hfin hcx hdisc_le
  have hfund : Int.IsFundamentalDiscr (4 * (3 : ℤ)) := by
    rw [Int.isFundamentalDiscr_iff_forall_prime]
    refine ⟨h4D, fun p hp ⟨e, he, hmod⟩ ↦ ?_⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hpe : (p : ℤ) ^ 2 * e = 12 := by linarith
    have hep : 0 < e := by nlinarith
    have hp4 : p < 4 := by nlinarith [show (p : ℤ) ^ 2 ≤ 12 by nlinarith]
    interval_cases p
    · have : e = 3 := by omega
      omega
    · omega
  have hmax : O = TauCeti.GlobalNumberFields.maximalNumberFieldOrder Q :=
    (TauCeti.QuadraticOrder.numberFieldOrder_eq_maximal_iff (4 * (3 : ℤ)) h4D).mpr hfund
  change Nat.card (TauCeti.GlobalNumberFields.Pic O) = 1
  rw [hmax]
  rw [Nat.card_congr (TauCeti.GlobalNumberFields.maximalOrderPicEquiv Q).toEquiv]
  rw [Nat.card_eq_fintype_card]
  exact NumberField.classNumber_eq_one_iff.mpr hpid

/-- Genuine-carrier counterexample (`README.md#formalization-notes`): at `D = 3, K = 11`, all
hypotheses of `lem.2.5`
hold (`13 ^ 2 - 3 * 4 ^ 2 = 11 ^ 2`), and `wideClassNumber 3 = 1`, yet no positive integer
solution `(X₁, Y₁, Z₁)` satisfies `Z₁ ∣ wideClassNumber 3` and `X₁ ^ 2 - 3 * Y₁ ^ 2 = 11 ^ Z₁`. -/
theorem lemma2_5_wide_counterexample :
    0 < (3 : ℤ) ∧ ¬ IsSquare (3 : ℤ) ∧ Odd (11 : ℤ) ∧ 1 < (11 : ℤ).natAbs ∧
    IsCoprime (3 : ℤ) 11 ∧ wideClassNumber 3 = 1 ∧
    (13 : ℤ) ^ 2 - 3 * 4 ^ 2 = 11 ^ 2 ∧ IsCoprime (13 : ℤ) 4 ∧
    ¬ ∃ X₁ Y₁ Z₁ : ℕ, 0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧ Z₁ ∣ wideClassNumber 3 ∧
      (X₁ : ℤ) ^ 2 - 3 * (Y₁ : ℤ) ^ 2 = 11 ^ Z₁ := by
  refine ⟨by decide, not_isSquare_three, ⟨5, by decide⟩, by decide, ?_, wideClassNumber_three,
    by decide, ?_, ?_⟩
  · exact isCoprime_int_iff_gcd.mpr (by decide)
  · exact isCoprime_int_iff_gcd.mpr (by decide)
  · rintro ⟨X₁, Y₁, Z₁, _, _, hZ₁, hdvd, hsol⟩
    rw [wideClassNumber_three] at hdvd
    have hZ₁_eq : Z₁ = 1 := Nat.eq_one_of_dvd_one hdvd
    subst hZ₁_eq
    have hmod : ((X₁ : ℤ) ^ 2) % 3 = 2 := by
      have : (X₁ : ℤ) ^ 2 = 3 * (Y₁ : ℤ) ^ 2 + 11 := by linarith
      omega
    have hr : (X₁ : ℤ) % 3 = 0 ∨ (X₁ : ℤ) % 3 = 1 ∨ (X₁ : ℤ) % 3 = 2 := by omega
    rw [pow_two, Int.mul_emod] at hmod
    rcases hr with h | h | h <;> rw [h] at hmod <;> revert hmod <;> decide

/-- Genuine-carrier counterexample (`README.md#formalization-notes`): at `D = 2, K = 119`
(`properClassNumber 2 = 1`),
both `(13, 5, 1)` and `(11, 1, 1)` are primitive solutions to $X^2 - 2 Y^2 = 119^1$, yet no
single base `(X₁, Y₁, Z₁)` satisfies `eq.2.36` and simultaneously represents both solutions. -/
theorem lemma2_5_single_class_counterexample :
    0 < (2 : ℤ) ∧ ¬ IsSquare (2 : ℤ) ∧ Odd (119 : ℤ) ∧ 1 < (119 : ℤ).natAbs ∧
    IsCoprime (2 : ℤ) 119 ∧
    (13 : ℤ) ^ 2 - 2 * 5 ^ 2 = 119 ^ 1 ∧ IsCoprime (13 : ℤ) 5 ∧
    (11 : ℤ) ^ 2 - 2 * 1 ^ 2 = 119 ^ 1 ∧ IsCoprime (11 : ℤ) 1 ∧
    ¬ ∃ X₁ Y₁ Z₁ : ℕ,
      0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧
      ((X₁ : ℤ) ^ 2 - 2 * (Y₁ : ℤ) ^ 2 = 119 ^ Z₁) ∧
      IsCoprime (X₁ : ℤ) (Y₁ : ℤ) ∧
      Z₁ ∣ properClassNumber 2 ∧
      (∀ (X Y : ℤ) (Z : ℕ), IsCoprime X Y → 0 < Z → X ^ 2 - 2 * Y ^ 2 = 119 ^ Z →
        ∃ t : ℕ, ∃ lam : ℤ, ∃ U V : ℤ,
          0 < t ∧ (lam = 1 ∨ lam = -1) ∧ Z = Z₁ * t ∧ U ^ 2 - 2 * V ^ 2 = 1 ∧
          (⟨X, Y⟩ : ℤ√2) = (⟨(X₁ : ℤ), lam * (Y₁ : ℤ)⟩ : ℤ√2) ^ t * ⟨U, V⟩) := by
  have hcop2_119 : IsCoprime (2 : ℤ) 119 := isCoprime_int_iff_gcd.mpr (by decide)
  have hcop13_5 : IsCoprime (13 : ℤ) 5 := isCoprime_int_iff_gcd.mpr (by decide)
  have hcop11_1 : IsCoprime (11 : ℤ) 1 := isCoprime_int_iff_gcd.mpr (by decide)
  refine ⟨by decide, not_isSquare_two, ⟨59, by decide⟩, by decide, hcop2_119,
    by decide, hcop13_5, by decide, hcop11_1, ?_⟩
  rintro ⟨X₁, Y₁, Z₁, _, _, hZ₁, hsol₁, _, _, hall⟩
  obtain ⟨t₁, lam₁, U₁, V₁, ht₁, hlam₁, hZ₁t₁, huv₁, hrep₁⟩ :=
    hall 13 5 1 hcop13_5 one_pos (by decide)
  obtain ⟨t₂, lam₂, U₂, V₂, ht₂, hlam₂, hZ₁t₂, huv₂, hrep₂⟩ :=
    hall 11 1 1 hcop11_1 one_pos (by decide)
  have h1_a : Z₁ = 1 ∧ t₁ = 1 := mul_eq_one.mp hZ₁t₁.symm
  have h1_b : Z₁ = 1 ∧ t₂ = 1 := mul_eq_one.mp hZ₁t₂.symm
  rcases h1_a with ⟨rfl, rfl⟩
  rcases h1_b with ⟨_, rfl⟩
  rw [pow_one] at hrep₁ hrep₂ hsol₁
  let b₁ : ℤ√2 := ⟨(X₁ : ℤ), lam₁ * (Y₁ : ℤ)⟩
  let b₂ : ℤ√2 := ⟨(X₁ : ℤ), lam₂ * (Y₁ : ℤ)⟩
  change (⟨13, 5⟩ : ℤ√2) = b₁ * ⟨U₁, V₁⟩ at hrep₁
  change (⟨11, 1⟩ : ℤ√2) = b₂ * ⟨U₂, V₂⟩ at hrep₂
  have hb₁_norm : b₁.norm = 119 := by
    have : lam₁ ^ 2 = 1 := by rcases hlam₁ with rfl | rfl <;> ring
    rw [Zsqrtd.norm_def]
    linear_combination hsol₁ - (2 * (Y₁ : ℤ) ^ 2) * this
  have hsame : ∀ {lam : ℤ}, lam₁ = lam → lam₂ = lam → False := by
    intro lam h1 h2
    have hbb : b₁ = b₂ := by simp [b₁, b₂, h1, h2]
    have hmul : (⟨13, 5⟩ : ℤ√2) * star (⟨11, 1⟩ : ℤ√2) =
        (119 : ℤ√2) * ((⟨U₁, V₁⟩ : ℤ√2) * star (⟨U₂, V₂⟩ : ℤ√2)) := by
      calc (⟨13, 5⟩ : ℤ√2) * star (⟨11, 1⟩ : ℤ√2)
          = (b₁ * ⟨U₁, V₁⟩) * star (b₁ * ⟨U₂, V₂⟩) := by rw [hrep₁, hrep₂, hbb]
        _ = (b₁ * star b₁) * ((⟨U₁, V₁⟩ : ℤ√2) * star (⟨U₂, V₂⟩ : ℤ√2)) := by
            rw [star_mul]; ring
        _ = (119 : ℤ√2) * ((⟨U₁, V₁⟩ : ℤ√2) * star (⟨U₂, V₂⟩ : ℤ√2)) := by
            rw [← Zsqrtd.norm_eq_mul_conj, hb₁_norm]; rfl
    have hre := congrArg Zsqrtd.re hmul
    have h133 : (119 : ℤ) ∣ 133 := ⟨((⟨U₁, V₁⟩ : ℤ√2) * star (⟨U₂, V₂⟩ : ℤ√2)).re, by
      simpa [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star] using hre⟩
    revert h133; decide
  have hopp : ∀ {lam : ℤ}, lam₁ = lam → lam₂ = -lam → False := by
    intro lam h1 h2
    have hbb : b₂ = star b₁ := by ext <;> simp [b₁, b₂, h1, h2]
    have hmul : (⟨13, 5⟩ : ℤ√2) * (⟨11, 1⟩ : ℤ√2) =
        (119 : ℤ√2) * ((⟨U₁, V₁⟩ : ℤ√2) * ⟨U₂, V₂⟩) := by
      calc (⟨13, 5⟩ : ℤ√2) * (⟨11, 1⟩ : ℤ√2)
          = (b₁ * ⟨U₁, V₁⟩) * (star b₁ * ⟨U₂, V₂⟩) := by rw [hrep₁, hrep₂, hbb]
        _ = (b₁ * star b₁) * ((⟨U₁, V₁⟩ : ℤ√2) * ⟨U₂, V₂⟩) := by ring
        _ = (119 : ℤ√2) * ((⟨U₁, V₁⟩ : ℤ√2) * ⟨U₂, V₂⟩) := by
            rw [← Zsqrtd.norm_eq_mul_conj, hb₁_norm]; rfl
    have hre := congrArg Zsqrtd.re hmul
    have h153 : (119 : ℤ) ∣ 153 := ⟨((⟨U₁, V₁⟩ : ℤ√2) * ⟨U₂, V₂⟩).re, by
      simpa [Zsqrtd.re_mul] using hre⟩
    revert h153; decide
  rcases hlam₁ with h1 | h1 <;> rcases hlam₂ with h2 | h2
  · exact hsame h1 h2
  · exact hopp h1 h2
  · exact hopp h1 (by rw [h2]; ring)
  · exact hsame h1 h2

end Counterexamples

end Papers.arxiv_2301_05431
