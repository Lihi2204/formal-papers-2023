module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, Jianqiang Zhao, "On Some Unramified
   Families of Motivic Euler Sums", arXiv:2309.06925, https://arxiv.org/abs/2309.06925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06925.Basic

import PaperLib.NumberTheory.MultipleZeta.HoffmanSeries
import PaperLib.NumberTheory.MultipleZeta.ShuffleRegularization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 6 Period Identity: $\{3\}_a, 4, \{3\}_b$ and $\{3\}_a, 1, \{3\}_b$ (`arXiv:2309.06925v1`)

This module proves the real multiple zeta value identity under standard Lean axioms needed for the
motivic lift of $\zeta_1^{\mathfrak{m}}(3_m)$ in Section 6 (`ThreeOneThree.lean`):
$$\sum_{\alpha = 0}^{m - 1} \zeta(3_\alpha, 4, 3_{m - 1 - \alpha}) =
  4 \sum_{\substack{a + b = m \\ 2 \nmid b}} \zeta(3_a, 1, 3_b)$$
for all $m \in \mathbb{N}$, via formal power-series double shuffle in `PowerSeries HoffmanAlgebra`.

## Main declarations

- `Papers.arxiv_2309_06925.sum_mzv_three_four_three_eq`: real MZV identity
  $\sum_{\alpha=0}^{m-1} \zeta(3_\alpha, 4, 3_{m-1-\alpha}) =
  4 \sum_{a+b=m,\, 2 \nmid b} \zeta(3_a, 1, 3_b)$ for all $m \in \mathbb{N}$.

## Source correspondence

Corresponds to Section 6 (Subsubsection 6.2.1, `\label{equ:type(i)Contr313}`) of
`main.tex` (`arXiv:2309.06925v1`):
- Real period comparison for `(6.6)` (`\label{equ:type(i)Contr313}`):
  `sum_mzv_three_four_three_eq`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta

section ThreeOneThreePeriod

/-! ### Left Letter Derivatives on `HoffmanAlgebra` and `PowerSeries HoffmanAlgebra` -/

private noncomputable def derivLetter (c : HoffmanLetter) :
    HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦
    match w.toList with
    | [] => 0
    | a :: u => if a = c then MonoidAlgebra.single (FreeMonoid.ofList u) 1 else 0

private noncomputable def coeffOne : HoffmanAlgebra →ₗ[ℚ] ℚ where
  toFun f := f.coeff 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coeffOne_apply (f : HoffmanAlgebra) : coeffOne f = f.coeff 1 := rfl

private lemma hoffman_linear_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L₁ L₂ : HoffmanAlgebra →ₗ[ℚ] V}
    (h : ∀ w : HoffmanWord, L₁ (MonoidAlgebra.single w 1) = L₂ (MonoidAlgebra.single w 1))
    (f : HoffmanAlgebra) : L₁ f = L₂ f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← mul_one (f.coeff w), ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul, h w]

private lemma hoffman_bilinear_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {B₁ B₂ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] V}
    (h : ∀ u v : HoffmanWord,
      B₁ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
      B₂ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1))
    (f g : HoffmanAlgebra) : B₁ f g = B₂ f g := by
  refine hoffman_linear_eq (L₁ := B₁.flip g) (L₂ := B₂.flip g) (fun u ↦ ?_) f
  exact hoffman_linear_eq (L₁ := B₁ (MonoidAlgebra.single u 1))
    (L₂ := B₂ (MonoidAlgebra.single u 1)) (h u) g

private lemma derivLetter_single (c : HoffmanLetter) (w : HoffmanWord) (q : ℚ) :
    derivLetter c (MonoidAlgebra.single w q) =
      q • match w.toList with
        | [] => 0
        | a :: u => if a = c then MonoidAlgebra.single (FreeMonoid.ofList u) 1 else 0 :=
  hoffmanLinearLift_single _ w q

@[simp]
private lemma derivLetter_one (c : HoffmanLetter) : derivLetter c 1 = 0 := by
  change derivLetter c (MonoidAlgebra.single 1 1) = 0
  simp [derivLetter_single]

private lemma derivLetter_of_mul_single (c a : HoffmanLetter) (u : HoffmanWord) :
    derivLetter c (MonoidAlgebra.single (FreeMonoid.of a * u) 1) =
      if a = c then MonoidAlgebra.single u 1 else 0 := by
  rw [derivLetter_single, one_smul, FreeMonoid.toList_of_mul]

private lemma derivLetter_mul_of_single (c a : HoffmanLetter) (f : HoffmanAlgebra) :
    derivLetter c (MonoidAlgebra.single (FreeMonoid.of a) 1 * f) =
      if a = c then f else 0 := by
  let L₁ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
    (derivLetter c).comp (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of a) 1))
  let L₂ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra := if a = c then LinearMap.id else 0
  refine hoffman_linear_eq (L₁ := L₁) (L₂ := L₂) (fun u ↦ ?_) f |>.trans ?_
  · change derivLetter c (MonoidAlgebra.single (FreeMonoid.of a) 1 * MonoidAlgebra.single u 1) =
      L₂ (MonoidAlgebra.single u 1)
    rw [MonoidAlgebra.single_mul_single, one_mul, derivLetter_of_mul_single]
    split_ifs with h <;> simp [L₂, h]
  · change L₂ f = if a = c then f else 0
    split_ifs with h <;> simp [L₂, h]

@[simp]
private lemma derivLetter_x_mul_x (f : HoffmanAlgebra) : derivLetter .x (hoffmanX * f) = f := by
  rw [hoffmanX_def, derivLetter_mul_of_single]; rfl

@[simp]
private lemma derivLetter_y_mul_x (f : HoffmanAlgebra) : derivLetter .y (hoffmanX * f) = 0 := by
  rw [hoffmanX_def, derivLetter_mul_of_single]; simp

@[simp]
private lemma derivLetter_x_mul_y (f : HoffmanAlgebra) : derivLetter .x (hoffmanY * f) = 0 := by
  rw [hoffmanY_def, derivLetter_mul_of_single]; simp

@[simp]
private lemma derivLetter_y_mul_y (f : HoffmanAlgebra) : derivLetter .y (hoffmanY * f) = f := by
  rw [hoffmanY_def, derivLetter_mul_of_single]; rfl

@[simp]
private lemma derivLetter_x_x : derivLetter .x hoffmanX = 1 := by
  simpa only [mul_one] using derivLetter_x_mul_x 1

@[simp]
private lemma derivLetter_y_x : derivLetter .y hoffmanX = 0 := by
  simpa only [mul_one] using derivLetter_y_mul_x 1

@[simp]
private lemma derivLetter_x_y : derivLetter .x hoffmanY = 0 := by
  simpa only [mul_one] using derivLetter_x_mul_y 1

@[simp]
private lemma derivLetter_y_y : derivLetter .y hoffmanY = 1 := by
  simpa only [mul_one] using derivLetter_y_mul_y 1

private lemma hoffman_decomp (f : HoffmanAlgebra) :
    f = (f.coeff 1) • 1 + hoffmanX * derivLetter .x f + hoffmanY * derivLetter .y f := by
  let L : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
    coeffOne.smulRight (1 : HoffmanAlgebra) +
      (LinearMap.mulLeft ℚ hoffmanX).comp (derivLetter .x) +
      (LinearMap.mulLeft ℚ hoffmanY).comp (derivLetter .y)
  refine hoffman_linear_eq (L₁ := LinearMap.id) (L₂ := L) (fun w ↦ ?_) f
  change MonoidAlgebra.single w 1 =
    (MonoidAlgebra.single w (1 : ℚ)).coeff 1 • 1 +
      hoffmanX * derivLetter .x (MonoidAlgebra.single w 1) +
      hoffmanY * derivLetter .y (MonoidAlgebra.single w 1)
  cases w using FreeMonoid.inductionOn' with
  | one => simp [show MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 from rfl]
  | of_mul a u =>
    have hne : FreeMonoid.of a * u ≠ 1 := fun h ↦ by
      have := congrArg FreeMonoid.toList h; simp at this
    have hc0 : (MonoidAlgebra.single (FreeMonoid.of a * u) (1 : ℚ)).coeff 1 = 0 := by
      simp [MonoidAlgebra.coeff_single, hne.symm]
    rw [hc0, zero_smul, zero_add, derivLetter_of_mul_single, derivLetter_of_mul_single]
    cases a
    · simp [hoffmanX_def, MonoidAlgebra.single_mul_single]
    · simp [hoffmanY_def, MonoidAlgebra.single_mul_single]

private lemma derivLetter_shuffle (c : HoffmanLetter) (f g : HoffmanAlgebra) :
    derivLetter c (hoffmanShuffle f g) =
      hoffmanShuffle (derivLetter c f) g + hoffmanShuffle f (derivLetter c g) := by
  let B₁ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
    hoffmanShuffle.compr₂ (derivLetter c)
  let B₂ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
    hoffmanShuffle.comp (derivLetter c) +
      (hoffmanShuffle.flip.comp (derivLetter c)).flip
  refine hoffman_bilinear_eq (B₁ := B₁) (B₂ := B₂) (fun u v ↦ ?_) f g
  change derivLetter c (hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) =
    hoffmanShuffle (derivLetter c (MonoidAlgebra.single u 1)) (MonoidAlgebra.single v 1) +
      hoffmanShuffle (MonoidAlgebra.single u 1) (derivLetter c (MonoidAlgebra.single v 1))
  cases u using FreeMonoid.inductionOn' with
  | one =>
    change derivLetter c (hoffmanShuffle 1 (MonoidAlgebra.single v 1)) =
      hoffmanShuffle (derivLetter c 1) (MonoidAlgebra.single v 1) +
        hoffmanShuffle 1 (derivLetter c (MonoidAlgebra.single v 1))
    simp
  | of_mul a u' =>
    cases v using FreeMonoid.inductionOn' with
    | one =>
      change derivLetter c (hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u') 1) 1) =
        hoffmanShuffle (derivLetter c (MonoidAlgebra.single (FreeMonoid.of a * u') 1)) 1 +
          hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u') 1) (derivLetter c 1)
      simp
    | of_mul b v' =>
      rw [hoffmanShuffle_of_mul_single, map_add, derivLetter_mul_of_single,
        derivLetter_mul_of_single, derivLetter_of_mul_single, derivLetter_of_mul_single]
      split_ifs with ha hb hb <;> simp

private lemma coeff_one_mul_of_single (a : HoffmanLetter) (f : HoffmanAlgebra) :
    (MonoidAlgebra.single (FreeMonoid.of a) 1 * f).coeff 1 = 0 := by
  let L : HoffmanAlgebra →ₗ[ℚ] ℚ :=
    coeffOne.comp (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of a) 1))
  refine hoffman_linear_eq (L₁ := L) (L₂ := 0) (fun u ↦ ?_) f
  dsimp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply,
    coeffOne_apply]
  rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single]
  have hne : FreeMonoid.of a * u ≠ 1 := fun h ↦ by
    have := congrArg FreeMonoid.toList h; simp at this
  simp [hne.symm]

private lemma coeff_one_hoffmanX_mul (f : HoffmanAlgebra) : (hoffmanX * f).coeff 1 = 0 := by
  rw [hoffmanX_def, coeff_one_mul_of_single]

private lemma coeff_one_hoffmanY_mul (f : HoffmanAlgebra) : (hoffmanY * f).coeff 1 = 0 := by
  rw [hoffmanY_def, coeff_one_mul_of_single]

private lemma coeff_one_hoffmanShuffle (f g : HoffmanAlgebra) :
    (hoffmanShuffle f g).coeff 1 = f.coeff 1 * g.coeff 1 := by
  let B₁ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] ℚ :=
    hoffmanShuffle.compr₂ coeffOne
  let B₂ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] ℚ :=
    { toFun := fun x ↦ (coeffOne x) • coeffOne
      map_add' := fun x₁ x₂ ↦ by simp [map_add, add_smul]
      map_smul' := fun q x ↦ by simp [map_smul, mul_smul] }
  refine hoffman_bilinear_eq (B₁ := B₁) (B₂ := B₂) (fun u v ↦ ?_) f g
  change (hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)).coeff 1 =
    (MonoidAlgebra.single u (1 : ℚ)).coeff 1 * (MonoidAlgebra.single v (1 : ℚ)).coeff 1
  cases u using FreeMonoid.inductionOn' with
  | one =>
    change (hoffmanShuffle 1 (MonoidAlgebra.single v 1)).coeff 1 =
      (1 : HoffmanAlgebra).coeff 1 * (MonoidAlgebra.single v (1 : ℚ)).coeff 1
    simp
  | of_mul a u' =>
    cases v using FreeMonoid.inductionOn' with
    | one =>
      change (hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u') 1) 1).coeff 1 =
        (MonoidAlgebra.single (FreeMonoid.of a * u') (1 : ℚ)).coeff 1 *
          (1 : HoffmanAlgebra).coeff 1
      simp
    | of_mul b v' =>
      have hne_u : FreeMonoid.of a * u' ≠ 1 := fun h ↦ by
        have := congrArg FreeMonoid.toList h; simp at this
      have hne_v : FreeMonoid.of b * v' ≠ 1 := fun h ↦ by
        have := congrArg FreeMonoid.toList h; simp at this
      rw [hoffmanShuffle_of_mul_single]
      change (MonoidAlgebra.single (FreeMonoid.of a) 1 *
          hoffmanShuffle (MonoidAlgebra.single u' 1)
            (MonoidAlgebra.single (FreeMonoid.of b * v') 1)).coeff 1 +
        (MonoidAlgebra.single (FreeMonoid.of b) 1 *
          hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u') 1)
            (MonoidAlgebra.single v' 1)).coeff 1 = _
      rw [coeff_one_mul_of_single, coeff_one_mul_of_single, zero_add]
      simp [MonoidAlgebra.coeff_single, hne_u.symm, hne_v.symm]

private noncomputable def seriesDeriv (c : HoffmanLetter) :
    PowerSeries HoffmanAlgebra →ₗ[ℚ] PowerSeries HoffmanAlgebra where
  toFun F := PowerSeries.mk fun n ↦ derivLetter c (F.coeff n)
  map_add' F G := by apply PowerSeries.ext; intro n; simp
  map_smul' q F := by apply PowerSeries.ext; intro n; simp

@[simp]
private lemma coeff_seriesDeriv (c : HoffmanLetter) (F : PowerSeries HoffmanAlgebra) (n : ℕ) :
    (seriesDeriv c F).coeff n = derivLetter c (F.coeff n) :=
  PowerSeries.coeff_mk n fun m ↦ derivLetter c (F.coeff m)

@[simp]
private lemma seriesDeriv_one (c : HoffmanLetter) : seriesDeriv c 1 = 0 := by
  apply PowerSeries.ext; intro n; cases n <;> simp [PowerSeries.coeff_one]

@[simp]
private lemma seriesDeriv_C (c : HoffmanLetter) (a : HoffmanAlgebra) :
    seriesDeriv c (PowerSeries.C a) = PowerSeries.C (derivLetter c a) := by
  apply PowerSeries.ext; intro n; cases n <;> simp [PowerSeries.coeff_C]

@[simp]
private lemma seriesDeriv_X_mul (c : HoffmanLetter) (F : PowerSeries HoffmanAlgebra) :
    seriesDeriv c (PowerSeries.X * F) = PowerSeries.X * seriesDeriv c F := by
  apply PowerSeries.ext; intro n; cases n <;> simp [PowerSeries.coeff_succ_X_mul]

@[simp]
private lemma seriesDeriv_x_C_x (F : PowerSeries HoffmanAlgebra) :
    seriesDeriv .x (PowerSeries.C hoffmanX * F) = F := by
  apply PowerSeries.ext; intro n
  simp [PowerSeries.coeff_C_mul]

@[simp]
private lemma seriesDeriv_y_C_x (F : PowerSeries HoffmanAlgebra) :
    seriesDeriv .y (PowerSeries.C hoffmanX * F) = 0 := by
  apply PowerSeries.ext; intro n
  simp [PowerSeries.coeff_C_mul]

@[simp]
private lemma seriesDeriv_x_C_y (F : PowerSeries HoffmanAlgebra) :
    seriesDeriv .x (PowerSeries.C hoffmanY * F) = 0 := by
  apply PowerSeries.ext; intro n
  simp [PowerSeries.coeff_C_mul]

@[simp]
private lemma seriesDeriv_y_C_y (F : PowerSeries HoffmanAlgebra) :
    seriesDeriv .y (PowerSeries.C hoffmanY * F) = F := by
  apply PowerSeries.ext; intro n
  simp [PowerSeries.coeff_C_mul]

private lemma seriesDeriv_seriesShuffle (c : HoffmanLetter) (F G : PowerSeries HoffmanAlgebra) :
    seriesDeriv c (seriesShuffle F G) =
      seriesShuffle (seriesDeriv c F) G + seriesShuffle F (seriesDeriv c G) := by
  apply PowerSeries.ext; intro n
  simp only [coeff_seriesDeriv, coeff_seriesShuffle, map_sum, map_add,
    derivLetter_shuffle, Finset.sum_add_distrib]

private def SeriesConstZero (F : PowerSeries HoffmanAlgebra) : Prop :=
  ∀ n, (F.coeff n).coeff 1 = 0

private lemma seriesConstZero_add {F G : PowerSeries HoffmanAlgebra}
    (hF : SeriesConstZero F) (hG : SeriesConstZero G) : SeriesConstZero (F + G) :=
  fun n ↦ by simp [hF n, hG n]

private lemma seriesConstZero_sub {F G : PowerSeries HoffmanAlgebra}
    (hF : SeriesConstZero F) (hG : SeriesConstZero G) : SeriesConstZero (F - G) :=
  fun n ↦ by simp [hF n, hG n]

private lemma seriesConstZero_X_mul {F : PowerSeries HoffmanAlgebra} (hF : SeriesConstZero F) :
    SeriesConstZero (PowerSeries.X * F) := fun n ↦ by
  cases n
  · simp
  · simpa [PowerSeries.coeff_succ_X_mul] using hF _

private lemma seriesConstZero_C_x (F : PowerSeries HoffmanAlgebra) :
    SeriesConstZero (PowerSeries.C hoffmanX * F) := fun n ↦ by
  rw [PowerSeries.coeff_C_mul, coeff_one_hoffmanX_mul]

private lemma seriesConstZero_seriesShuffle_left {F : PowerSeries HoffmanAlgebra}
    (hF : SeriesConstZero F) (G : PowerSeries HoffmanAlgebra) :
    SeriesConstZero (seriesShuffle F G) := fun n ↦ by
  rw [← coeffOne_apply, coeff_seriesShuffle, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [coeffOne_apply, coeff_one_hoffmanShuffle, hF p.1, zero_mul]

private lemma seriesConstZero_seriesShuffle_right (F : PowerSeries HoffmanAlgebra)
    {G : PowerSeries HoffmanAlgebra} (hG : SeriesConstZero G) :
    SeriesConstZero (seriesShuffle F G) := fun n ↦ by
  rw [seriesShuffle_comm]; exact seriesConstZero_seriesShuffle_left hG F n

private lemma eq_of_seriesConstZero {F : PowerSeries HoffmanAlgebra} (hF : SeriesConstZero F) :
    F = PowerSeries.C hoffmanX * seriesDeriv .x F + PowerSeries.C hoffmanY * seriesDeriv .y F := by
  apply PowerSeries.ext; intro n
  simp only [map_add, PowerSeries.coeff_C_mul, coeff_seriesDeriv]
  conv_lhs => rw [hoffman_decomp (F.coeff n), hF n, zero_smul, zero_add]

/-! ### Stuffle Recurrence for $z_a$ and Generating Series Setup -/

private lemma hoffmanZ_mem_hoffmanZero {k : ℕ} (hk : 2 ≤ k) : hoffmanZ k ∈ HoffmanZero := by
  have hx : FreeMonoid.of HoffmanLetter.x ^ (k - 1) =
      FreeMonoid.of HoffmanLetter.x ^ (k - 2) * FreeMonoid.of HoffmanLetter.x := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, pow_succ]
  rw [hoffmanZ_def, hoffmanY_def, hoffmanX_def, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.single_mul_single, one_mul, hx, ← mul_assoc]
  exact single_mem_hoffmanZero (isHoffmanZeroWord_y_mul_x _) 1

private lemma single_posIndex_cons_z (a : ℕ+) (ks : List ℕ+) :
    MonoidAlgebra.single (hoffmanPosIndexEquiv (a :: ks)).1 (1 : ℚ) =
      hoffmanZ a.val * MonoidAlgebra.single (hoffmanPosIndexEquiv ks).1 1 := by
  have hxpow : hoffmanX ^ (a.val - 1) =
      MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)) 1 := by
    rw [hoffmanX_def, MonoidAlgebra.single_pow, one_pow]
  rw [hoffmanPosIndexEquiv_apply, List.map_cons, hoffmanWordOfIndex_cons, hoffmanZ_def,
    hoffmanY_def, hxpow, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, one_mul, hoffmanPosIndexEquiv_apply]

private lemma hoffmanStuffle_hoffmanZ_mul (a b : ℕ+) {f g : HoffmanAlgebra}
    (hf : f ∈ HoffmanOne) (hg : g ∈ HoffmanOne) :
    hoffmanStuffle (hoffmanZ a.val * f) (hoffmanZ b.val * g) =
      hoffmanZ a.val * hoffmanStuffle f (hoffmanZ b.val * g) +
        hoffmanZ b.val * hoffmanStuffle (hoffmanZ a.val * f) g +
        hoffmanZ (a + b).val * hoffmanStuffle f g := by
  have hsingle (us vs : List ℕ+) :
      hoffmanStuffle (hoffmanZ a.val * MonoidAlgebra.single (hoffmanPosIndexEquiv us).1 1)
          (hoffmanZ b.val * MonoidAlgebra.single (hoffmanPosIndexEquiv vs).1 1) =
        hoffmanZ a.val *
            hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv us).1 1)
              (hoffmanZ b.val * MonoidAlgebra.single (hoffmanPosIndexEquiv vs).1 1) +
          hoffmanZ b.val *
            hoffmanStuffle (hoffmanZ a.val * MonoidAlgebra.single (hoffmanPosIndexEquiv us).1 1)
              (MonoidAlgebra.single (hoffmanPosIndexEquiv vs).1 1) +
          hoffmanZ (a + b).val *
            hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv us).1 1)
              (MonoidAlgebra.single (hoffmanPosIndexEquiv vs).1 1) := by
    rw [← single_posIndex_cons_z a us, ← single_posIndex_cons_z b vs,
      hoffmanStuffle_posIndex_single, indexStuffle_cons_cons, List.map_append, List.map_append,
      List.sum_append, List.sum_append]
    have hmul_sum (r : HoffmanAlgebra) (L : List HoffmanAlgebra) :
        r * L.sum = (L.map (r * ·)).sum := by
      induction L with | nil => simp | cons x xs ih => simp [mul_add, ih]
    simp only [hoffmanStuffle_posIndex_single]
    congr 1
    · congr 1
      · rw [hmul_sum, List.map_map, List.map_map]; congr 1
        exact List.map_congr_left fun ms _ ↦ by
          dsimp only [Function.comp_apply]; exact single_posIndex_cons_z a ms
      · rw [hmul_sum, List.map_map, List.map_map]; congr 1
        exact List.map_congr_left fun ms _ ↦ by
          dsimp only [Function.comp_apply]; exact single_posIndex_cons_z b ms
    · rw [hmul_sum, List.map_map, List.map_map]; congr 1
      exact List.map_congr_left fun ms _ ↦ by
        dsimp only [Function.comp_apply]; exact single_posIndex_cons_z (a + b) ms
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, Finset.mul_sum, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hv1 := mem_hoffmanOne_iff.mp hf v (Finsupp.mem_support_iff.mp hv)
  have hu1 := mem_hoffmanOne_iff.mp hg u (Finsupp.mem_support_iff.mp hu)
  let kv := hoffmanPosIndexEquiv.symm ⟨v, hv1⟩
  let ku := hoffmanPosIndexEquiv.symm ⟨u, hu1⟩
  have hkv : (hoffmanPosIndexEquiv kv).1 = v :=
    congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨v, hv1⟩)
  have hku : (hoffmanPosIndexEquiv ku).1 = u :=
    congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨u, hu1⟩)
  have hsv : MonoidAlgebra.single v (f.coeff v) =
      f.coeff v • MonoidAlgebra.single (hoffmanPosIndexEquiv kv).1 1 := by
    rw [hkv, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hsu : MonoidAlgebra.single u (g.coeff u) =
      g.coeff u • MonoidAlgebra.single (hoffmanPosIndexEquiv ku).1 1 := by
    rw [hku, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp only [hsv, hsu, mul_smul_comm, map_smul, LinearMap.smul_apply, smul_smul]
  rw [mul_comm (g.coeff u) (f.coeff v), ← smul_add, ← smul_add, hsingle kv ku]

private lemma seriesStuffle_hoffmanZ_mul (a b : ℕ+) {F G : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanOne) (hG : ∀ n, G.coeff n ∈ HoffmanOne) :
    seriesStuffle (PowerSeries.C (hoffmanZ a.val) * F) (PowerSeries.C (hoffmanZ b.val) * G) =
      PowerSeries.C (hoffmanZ a.val) * seriesStuffle F (PowerSeries.C (hoffmanZ b.val) * G) +
        PowerSeries.C (hoffmanZ b.val) * seriesStuffle (PowerSeries.C (hoffmanZ a.val) * F) G +
        PowerSeries.C (hoffmanZ (a + b).val) * seriesStuffle F G := by
  apply PowerSeries.ext; intro n
  simp only [map_add, PowerSeries.coeff_C_mul, coeff_seriesStuffle, Finset.mul_sum,
    hoffmanStuffle_hoffmanZ_mul a b (hF _) (hG _), Finset.sum_add_distrib]

private lemma seriesStuffle_X_mul_left (F G : PowerSeries HoffmanAlgebra) :
    seriesStuffle (PowerSeries.X * F) G = PowerSeries.X * seriesStuffle F G := by
  rw [PowerSeries.X_mul, seriesStuffle_mul_X_left, ← PowerSeries.X_mul]

private lemma seriesStuffle_X_mul_right (F G : PowerSeries HoffmanAlgebra) :
    seriesStuffle F (PowerSeries.X * G) = PowerSeries.X * seriesStuffle F G := by
  rw [seriesStuffle_comm, seriesStuffle_X_mul_left, seriesStuffle_comm]

private lemma seriesShuffle_X_mul_left (F G : PowerSeries HoffmanAlgebra) :
    seriesShuffle (PowerSeries.X * F) G = PowerSeries.X * seriesShuffle F G := by
  rw [PowerSeries.X_mul, seriesShuffle_mul_X_left, ← PowerSeries.X_mul]

private lemma seriesShuffle_X_mul_right (F G : PowerSeries HoffmanAlgebra) :
    seriesShuffle F (PowerSeries.X * G) = PowerSeries.X * seriesShuffle F G := by
  rw [seriesShuffle_comm, seriesShuffle_X_mul_left, seriesShuffle_comm]

/-! ### Generating Series $Z$, $W$, $Z_{\mathrm{even}}$, and Stuffle / Shuffle Equations -/

private noncomputable def z3Series : PowerSeries HoffmanAlgebra :=
  PowerSeries.mk fun n ↦ hoffmanZ 3 ^ n

private noncomputable def z3EvenSeries : PowerSeries HoffmanAlgebra :=
  PowerSeries.mk fun n ↦ if Even n then hoffmanZ 3 ^ n else 0

private noncomputable def wSeries : PowerSeries HoffmanAlgebra :=
  z3Series * PowerSeries.C (hoffmanZ 2)

@[simp]
private lemma coeff_z3Series (n : ℕ) : z3Series.coeff n = hoffmanZ 3 ^ n :=
  PowerSeries.coeff_mk n _

@[simp]
private lemma coeff_z3EvenSeries (n : ℕ) :
    z3EvenSeries.coeff n = if Even n then hoffmanZ 3 ^ n else 0 :=
  PowerSeries.coeff_mk n _

private lemma coeff_wSeries (n : ℕ) : wSeries.coeff n = hoffmanZ 3 ^ n * hoffmanZ 2 := by
  rw [wSeries, PowerSeries.coeff_mul_C, coeff_z3Series]

private lemma z3Series_mem_hoffmanZero (n : ℕ) : z3Series.coeff n ∈ HoffmanZero := by
  rw [coeff_z3Series]
  induction n with
  | zero => simpa using one_mem_hoffmanZero
  | succ n ih => rw [pow_succ]; exact mul_mem_hoffmanZero ih (hoffmanZ_mem_hoffmanZero (by omega))

private lemma wSeries_mem_hoffmanZero (n : ℕ) : wSeries.coeff n ∈ HoffmanZero := by
  rw [coeff_wSeries, ← coeff_z3Series]
  exact mul_mem_hoffmanZero (z3Series_mem_hoffmanZero n) (hoffmanZ_mem_hoffmanZero (by omega))

private lemma C_z2_mul_mem_hoffmanZero {F : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanZero) (n : ℕ) :
    (PowerSeries.C (hoffmanZ 2) * F).coeff n ∈ HoffmanZero := by
  rw [PowerSeries.coeff_C_mul]
  exact mul_mem_hoffmanZero (hoffmanZ_mem_hoffmanZero (by omega)) (hF n)

private lemma z3Series_eq :
    z3Series = 1 + PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * z3Series) := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp
  | succ n =>
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, pow_succ']

private lemma one_sub_X_z3_mul_z3Series :
    (1 - PowerSeries.X * PowerSeries.C (hoffmanZ 3)) * z3Series = 1 := by
  rw [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add]
  exact z3Series_eq

private lemma z3Series_mul_one_sub_X_z3 :
    z3Series * (1 - PowerSeries.X * PowerSeries.C (hoffmanZ 3)) = 1 := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [PowerSeries.coeff_mul]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.X_mul (φ := PowerSeries.C (hoffmanZ 3)),
      ← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, coeff_z3Series,
      coeff_z3Series, pow_succ, sub_self]
    simp [PowerSeries.coeff_one]

private lemma one_add_X_z3_mul_z3EvenSeries :
    (1 + PowerSeries.X * PowerSeries.C (hoffmanZ 3)) * z3EvenSeries = z3Series := by
  apply PowerSeries.ext; intro n; cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, coeff_z3EvenSeries, coeff_z3Series, mul_assoc,
      PowerSeries.coeff_zero_X_mul, add_zero]
    simp
  | succ n =>
    rw [add_mul, one_mul, mul_assoc, map_add, coeff_z3EvenSeries,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_z3EvenSeries, coeff_z3Series]
    by_cases hn : Even n
    · have hnot : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hnot, pow_succ']
    · have hev : Even (n + 1) := Nat.even_add_one.mpr hn
      simp [hn, hev]

private lemma wSeries_eq :
    wSeries = PowerSeries.C (hoffmanZ 2) +
      PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * wSeries) := by
  calc
    wSeries = (1 + PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * z3Series)) *
        PowerSeries.C (hoffmanZ 2) := by rw [wSeries, ← z3Series_eq]
    _ = PowerSeries.C (hoffmanZ 2) +
          PowerSeries.X * (PowerSeries.C (hoffmanZ 3) *
            (z3Series * PowerSeries.C (hoffmanZ 2))) := by
        simp only [add_mul, one_mul, mul_assoc]
    _ = _ := rfl

private lemma left_cancel_one_add_X_z3 {A B : PowerSeries HoffmanAlgebra}
    (h : (1 + PowerSeries.X * PowerSeries.C (hoffmanZ 3)) * A =
      (1 + PowerSeries.X * PowerSeries.C (hoffmanZ 3)) * B) : A = B := by
  let U : PowerSeries HoffmanAlgebra := PowerSeries.mk fun n ↦ (-hoffmanZ 3) ^ n
  have hinv : U * (1 + PowerSeries.X * PowerSeries.C (hoffmanZ 3)) = 1 := by
    apply PowerSeries.ext; intro n; cases n with
    | zero => simp [U, PowerSeries.coeff_mul]
    | succ n =>
      rw [mul_add, mul_one, map_add, PowerSeries.coeff_mk,
        PowerSeries.X_mul (φ := PowerSeries.C (hoffmanZ 3)), ← mul_assoc,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
        pow_succ, mul_neg, neg_add_cancel]
      simp [PowerSeries.coeff_one]
  have := congrArg (U * ·) h
  simpa only [← mul_assoc, hinv, one_mul] using this

private lemma series_stuffle_identity :
    seriesStuffle (PowerSeries.C (hoffmanZ 2) * z3Series) wSeries -
        seriesStuffle z3Series (PowerSeries.C (hoffmanZ 2) * wSeries) =
      z3Series * PowerSeries.C (hoffmanZ 4 + hoffmanZ 2 * hoffmanZ 2) * z3Series := by
  set T₁ := seriesStuffle (PowerSeries.C (hoffmanZ 2) * z3Series) wSeries
  set T₂ := seriesStuffle z3Series (PowerSeries.C (hoffmanZ 2) * wSeries)
  have hZ1 : ∀ n, z3Series.coeff n ∈ HoffmanOne := fun n ↦
    hoffmanZero_le_hoffmanOne (z3Series_mem_hoffmanZero n)
  have hW1 : ∀ n, wSeries.coeff n ∈ HoffmanOne := fun n ↦
    hoffmanZero_le_hoffmanOne (wSeries_mem_hoffmanZero n)
  have hZ_eq : PowerSeries.C (hoffmanZ 3) * (PowerSeries.X * z3Series) = z3Series - 1 := by
    rw [← mul_assoc, ← PowerSeries.X_mul, mul_assoc]
    exact eq_sub_of_add_eq' z3Series_eq.symm
  have hW_eq : PowerSeries.C (hoffmanZ 3) * (PowerSeries.X * wSeries) =
      wSeries - PowerSeries.C (hoffmanZ 2) := by
    rw [← mul_assoc, ← PowerSeries.X_mul, mul_assoc]
    exact eq_sub_of_add_eq' wSeries_eq.symm
  have hT₁ : T₁ =
      PowerSeries.C (hoffmanZ 2) * seriesStuffle z3Series (PowerSeries.C (hoffmanZ 2)) +
        PowerSeries.C (hoffmanZ 2 * hoffmanZ 2) * z3Series +
        PowerSeries.C (hoffmanZ 4) * z3Series +
        PowerSeries.X * (PowerSeries.C (hoffmanZ 2) *
          seriesStuffle z3Series (PowerSeries.C (hoffmanZ 3) * wSeries)) +
        PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * T₁) +
        PowerSeries.X * (PowerSeries.C (hoffmanZ 5) * seriesStuffle z3Series wSeries) := by
    conv_lhs => dsimp only [T₁]; rw [wSeries_eq, map_add]
    have hA : seriesStuffle (PowerSeries.C (hoffmanZ 2) * z3Series) (PowerSeries.C (hoffmanZ 2)) =
        PowerSeries.C (hoffmanZ 2) * seriesStuffle z3Series (PowerSeries.C (hoffmanZ 2)) +
          PowerSeries.C (hoffmanZ 2) *
            seriesStuffle (PowerSeries.C (hoffmanZ 2) * z3Series) 1 +
          PowerSeries.C (hoffmanZ 4) * seriesStuffle z3Series 1 := by
      have h1 : ∀ n, (1 : PowerSeries HoffmanAlgebra).coeff n ∈ HoffmanOne := fun n ↦ by
        cases n
        · simpa using one_mem_hoffmanOne
        · simp
      have := seriesStuffle_hoffmanZ_mul (2 : ℕ+) (2 : ℕ+) hZ1 h1
      simpa only [mul_one, PNat.val_ofNat, show ((2 : ℕ+) + (2 : ℕ+)).val = 4 by rfl] using this
    have hA1 : seriesStuffle (PowerSeries.C (hoffmanZ 2) * z3Series) 1 =
        PowerSeries.C (hoffmanZ 2) * z3Series :=
      seriesStuffle_one_right fun n ↦
        hoffmanZero_le_hoffmanOne (C_z2_mul_mem_hoffmanZero z3Series_mem_hoffmanZero n)
    have hZ1' : seriesStuffle z3Series 1 = z3Series := seriesStuffle_one_right hZ1
    rw [hA1, hZ1', ← mul_assoc (PowerSeries.C (hoffmanZ 2)), ← PowerSeries.C.map_mul] at hA
    have hB : seriesStuffle (PowerSeries.C (hoffmanZ 2) * z3Series)
          (PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * wSeries)) =
        PowerSeries.X * (PowerSeries.C (hoffmanZ 2) *
            seriesStuffle z3Series (PowerSeries.C (hoffmanZ 3) * wSeries) +
          PowerSeries.C (hoffmanZ 3) * T₁ +
          PowerSeries.C (hoffmanZ 5) * seriesStuffle z3Series wSeries) := by
      rw [seriesStuffle_X_mul_right]
      congr 1
      have := seriesStuffle_hoffmanZ_mul (2 : ℕ+) (3 : ℕ+) hZ1 hW1
      simpa only [PNat.val_ofNat, show ((2 : ℕ+) + (3 : ℕ+)).val = 5 by rfl] using this
    rw [hA, hB, mul_add, mul_add]
    abel
  have hT₂ : T₂ =
      PowerSeries.C (hoffmanZ 2) * wSeries +
        PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * T₂) +
        PowerSeries.X * (PowerSeries.C (hoffmanZ 2) *
          seriesStuffle (PowerSeries.C (hoffmanZ 3) * z3Series) wSeries) +
        PowerSeries.X * (PowerSeries.C (hoffmanZ 5) * seriesStuffle z3Series wSeries) := by
    conv_lhs => dsimp only [T₂]; rw [z3Series_eq, map_add, LinearMap.add_apply]
    have h1 : seriesStuffle 1 (PowerSeries.C (hoffmanZ 2) * wSeries) =
        PowerSeries.C (hoffmanZ 2) * wSeries :=
      seriesStuffle_one_left fun n ↦
        hoffmanZero_le_hoffmanOne (C_z2_mul_mem_hoffmanZero wSeries_mem_hoffmanZero n)
    have h2 : seriesStuffle (PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * z3Series))
          (PowerSeries.C (hoffmanZ 2) * wSeries) =
        PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * T₂ +
          PowerSeries.C (hoffmanZ 2) *
            seriesStuffle (PowerSeries.C (hoffmanZ 3) * z3Series) wSeries +
          PowerSeries.C (hoffmanZ 5) * seriesStuffle z3Series wSeries) := by
      rw [seriesStuffle_X_mul_left]
      congr 1
      have := seriesStuffle_hoffmanZ_mul (3 : ℕ+) (2 : ℕ+) hZ1 hW1
      simpa only [PNat.val_ofNat, show ((3 : ℕ+) + (2 : ℕ+)).val = 5 by rfl] using this
    rw [h1, h2, mul_add, mul_add]
    abel
  have hmid :
      PowerSeries.X * (PowerSeries.C (hoffmanZ 2) *
          seriesStuffle z3Series (PowerSeries.C (hoffmanZ 3) * wSeries)) -
        PowerSeries.X * (PowerSeries.C (hoffmanZ 2) *
          seriesStuffle (PowerSeries.C (hoffmanZ 3) * z3Series) wSeries) =
      PowerSeries.C (hoffmanZ 2) *
        (wSeries - seriesStuffle z3Series (PowerSeries.C (hoffmanZ 2))) := by
    have hX1 : PowerSeries.X * (PowerSeries.C (hoffmanZ 2) *
          seriesStuffle z3Series (PowerSeries.C (hoffmanZ 3) * wSeries)) =
        PowerSeries.C (hoffmanZ 2) *
          seriesStuffle z3Series (PowerSeries.C (hoffmanZ 3) * (PowerSeries.X * wSeries)) := by
      rw [← mul_assoc PowerSeries.X, PowerSeries.X_mul (φ := PowerSeries.C (hoffmanZ 2)),
        mul_assoc, ← seriesStuffle_X_mul_right, ← mul_assoc PowerSeries.X,
        PowerSeries.X_mul (φ := PowerSeries.C (hoffmanZ 3)), mul_assoc]
    have hX2 : PowerSeries.X * (PowerSeries.C (hoffmanZ 2) *
          seriesStuffle (PowerSeries.C (hoffmanZ 3) * z3Series) wSeries) =
        PowerSeries.C (hoffmanZ 2) *
          seriesStuffle (PowerSeries.C (hoffmanZ 3) * (PowerSeries.X * z3Series)) wSeries := by
      rw [← mul_assoc PowerSeries.X, PowerSeries.X_mul (φ := PowerSeries.C (hoffmanZ 2)),
        mul_assoc, ← seriesStuffle_X_mul_left, ← mul_assoc PowerSeries.X,
        PowerSeries.X_mul (φ := PowerSeries.C (hoffmanZ 3)), mul_assoc]
    rw [hX1, hX2, hW_eq, hZ_eq, map_sub, map_sub, LinearMap.sub_apply,
      seriesStuffle_one_left hW1, ← mul_sub]
    congr 1
    abel
  have hdiff : (1 - PowerSeries.X * PowerSeries.C (hoffmanZ 3)) * (T₁ - T₂) =
      PowerSeries.C (hoffmanZ 4 + hoffmanZ 2 * hoffmanZ 2) * z3Series := by
    rw [sub_mul, one_mul, mul_assoc, PowerSeries.C.map_add, add_mul]
    calc
      T₁ - T₂ - PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * (T₁ - T₂))
        = PowerSeries.C (hoffmanZ 2) * seriesStuffle z3Series (PowerSeries.C (hoffmanZ 2)) +
            PowerSeries.C (hoffmanZ 2 * hoffmanZ 2) * z3Series +
            PowerSeries.C (hoffmanZ 4) * z3Series -
            PowerSeries.C (hoffmanZ 2) * wSeries +
            (PowerSeries.X * (PowerSeries.C (hoffmanZ 2) *
                seriesStuffle z3Series (PowerSeries.C (hoffmanZ 3) * wSeries)) -
              PowerSeries.X * (PowerSeries.C (hoffmanZ 2) *
                seriesStuffle (PowerSeries.C (hoffmanZ 3) * z3Series) wSeries)) := by
          nth_rw 1 [hT₁]
          nth_rw 1 [hT₂]
          rw [mul_sub, mul_sub]
          abel
      _ = PowerSeries.C (hoffmanZ 4) * z3Series +
            PowerSeries.C (hoffmanZ 2 * hoffmanZ 2) * z3Series := by
          rw [hmid, mul_sub (PowerSeries.C (hoffmanZ 2))]
          abel
  have hmul := congrArg (z3Series * ·) hdiff
  rw [← mul_assoc, z3Series_mul_one_sub_X_z3, one_mul, ← mul_assoc] at hmul
  exact hmul

private lemma derivLetter_y_z2_mul (f : HoffmanAlgebra) :
    derivLetter .y (hoffmanZ 2 * f) = hoffmanX * f := by
  rw [hoffmanZ_def, pow_one, mul_assoc, derivLetter_y_mul_y]

private lemma derivLetter_x_z2_mul (f : HoffmanAlgebra) :
    derivLetter .x (hoffmanZ 2 * f) = 0 := by
  rw [hoffmanZ_def, pow_one, mul_assoc, derivLetter_x_mul_y]

@[simp]
private lemma derivLetter_x_z2 : derivLetter .x (hoffmanZ 2) = 0 := by
  simpa only [mul_one] using derivLetter_x_z2_mul 1

@[simp]
private lemma derivLetter_y_z2 : derivLetter .y (hoffmanZ 2) = hoffmanX := by
  simpa only [mul_one] using derivLetter_y_z2_mul 1

private lemma derivLetter_y_z3_mul (f : HoffmanAlgebra) :
    derivLetter .y (hoffmanZ 3 * f) = hoffmanX * (hoffmanX * f) := by
  rw [hoffmanZ_def, show (3 : ℕ) - 1 = 2 by rfl, sq, mul_assoc, mul_assoc, derivLetter_y_mul_y]

private lemma derivLetter_x_z3_mul (f : HoffmanAlgebra) :
    derivLetter .x (hoffmanZ 3 * f) = 0 := by
  rw [hoffmanZ_def, mul_assoc, derivLetter_x_mul_y]

@[simp]
private lemma seriesDeriv_x_C_z2_mul (F : PowerSeries HoffmanAlgebra) :
    seriesDeriv .x (PowerSeries.C (hoffmanZ 2) * F) = 0 := by
  apply PowerSeries.ext; intro n
  simp [PowerSeries.coeff_C_mul, derivLetter_x_z2_mul]

@[simp]
private lemma seriesDeriv_y_C_z2_mul (F : PowerSeries HoffmanAlgebra) :
    seriesDeriv .y (PowerSeries.C (hoffmanZ 2) * F) = PowerSeries.C hoffmanX * F := by
  apply PowerSeries.ext; intro n
  simp [PowerSeries.coeff_C_mul, derivLetter_y_z2_mul]

@[simp]
private lemma seriesDeriv_x_C_z3_mul (F : PowerSeries HoffmanAlgebra) :
    seriesDeriv .x (PowerSeries.C (hoffmanZ 3) * F) = 0 := by
  apply PowerSeries.ext; intro n
  simp [PowerSeries.coeff_C_mul, derivLetter_x_z3_mul]

@[simp]
private lemma seriesDeriv_y_C_z3_mul (F : PowerSeries HoffmanAlgebra) :
    seriesDeriv .y (PowerSeries.C (hoffmanZ 3) * F) =
      PowerSeries.C hoffmanX * (PowerSeries.C hoffmanX * F) := by
  apply PowerSeries.ext; intro n
  simp [PowerSeries.coeff_C_mul, derivLetter_y_z3_mul]

@[simp]
private lemma seriesDeriv_x_z3Series : seriesDeriv .x z3Series = 0 := by
  conv_lhs => rw [z3Series_eq]
  rw [map_add, seriesDeriv_one, zero_add, seriesDeriv_X_mul, seriesDeriv_x_C_z3_mul, mul_zero]

@[simp]
private lemma seriesDeriv_y_z3Series :
    seriesDeriv .y z3Series =
      PowerSeries.X * (PowerSeries.C hoffmanX * (PowerSeries.C hoffmanX * z3Series)) := by
  conv_lhs => rw [z3Series_eq]
  rw [map_add, seriesDeriv_one, zero_add, seriesDeriv_X_mul, seriesDeriv_y_C_z3_mul]

@[simp]
private lemma seriesDeriv_x_wSeries : seriesDeriv .x wSeries = 0 := by
  conv_lhs => rw [wSeries_eq]
  rw [map_add, seriesDeriv_C, derivLetter_x_z2, map_zero, zero_add, seriesDeriv_X_mul,
    seriesDeriv_x_C_z3_mul, mul_zero]

@[simp]
private lemma seriesDeriv_y_wSeries :
    seriesDeriv .y wSeries =
      PowerSeries.C hoffmanX +
        PowerSeries.X * (PowerSeries.C hoffmanX * (PowerSeries.C hoffmanX * wSeries)) := by
  conv_lhs => rw [wSeries_eq]
  rw [map_add, seriesDeriv_C, derivLetter_y_z2, seriesDeriv_X_mul, seriesDeriv_y_C_z3_mul]

private lemma series_shuffle_identity :
    seriesShuffle (PowerSeries.C (hoffmanZ 2) * z3Series) wSeries -
        seriesShuffle z3Series (PowerSeries.C (hoffmanZ 2) * wSeries) =
      z3Series * PowerSeries.C (hoffmanZ 2 * hoffmanZ 2) * z3Series +
        (4 : ℚ) • (z3Series * PowerSeries.C hoffmanY *
          PowerSeries.C (hoffmanZ 3) * z3EvenSeries) := by
  let Z := z3Series
  let W := wSeries
  let Cx : PowerSeries HoffmanAlgebra := PowerSeries.C hoffmanX
  let Cy : PowerSeries HoffmanAlgebra := PowerSeries.C hoffmanY
  set S := seriesShuffle (PowerSeries.C (hoffmanZ 2) * z3Series) wSeries -
    seriesShuffle z3Series (PowerSeries.C (hoffmanZ 2) * wSeries)
  have hS_const : SeriesConstZero S := by
    refine seriesConstZero_sub (seriesConstZero_seriesShuffle_left ?_ wSeries)
      (seriesConstZero_seriesShuffle_right z3Series ?_) <;>
    exact fun n ↦ by
      rw [PowerSeries.coeff_C_mul, hoffmanZ_def, pow_one, mul_assoc, coeff_one_hoffmanY_mul]
  have hDx_S : seriesDeriv .x S = 0 := by
    simp [S, seriesDeriv_seriesShuffle]
  set DyS := seriesDeriv .y S
  have hDyS : DyS =
      seriesShuffle (Cx * Z) W +
        seriesShuffle (PowerSeries.C (hoffmanZ 2) * Z)
          (Cx + PowerSeries.X * (Cx * (Cx * W))) -
        seriesShuffle (PowerSeries.X * (Cx * (Cx * Z))) (PowerSeries.C (hoffmanZ 2) * W) -
        seriesShuffle Z (Cx * W) := by
    dsimp only [Z, W, Cx]
    simp only [S, DyS, map_sub, seriesDeriv_seriesShuffle, seriesDeriv_y_C_z2_mul,
      seriesDeriv_y_wSeries, seriesDeriv_y_z3Series]
    abel
  have hDyS_const : SeriesConstZero DyS := by
    rw [hDyS]
    refine seriesConstZero_sub (seriesConstZero_sub (seriesConstZero_add
      (seriesConstZero_seriesShuffle_left (seriesConstZero_C_x _) _)
      (seriesConstZero_seriesShuffle_left (fun n ↦ by
        rw [PowerSeries.coeff_C_mul, hoffmanZ_def, pow_one, mul_assoc, coeff_one_hoffmanY_mul]) _))
      (seriesConstZero_seriesShuffle_left (seriesConstZero_X_mul (seriesConstZero_C_x _)) _))
      (seriesConstZero_seriesShuffle_right _ (seriesConstZero_C_x _))
  set Q := seriesShuffle (Cx * Z) W - seriesShuffle Z (Cx * W)
  have hQ_const : SeriesConstZero Q :=
    seriesConstZero_sub (seriesConstZero_seriesShuffle_left (seriesConstZero_C_x _) _)
      (seriesConstZero_seriesShuffle_right _ (seriesConstZero_C_x _))
  have hDx_Q : seriesDeriv .x Q = 0 := by
    dsimp only [Q, Z, W, Cx]
    simp [seriesDeriv_seriesShuffle]
  set DyQ := seriesDeriv .y Q
  have hDyQ : DyQ =
      seriesShuffle (Cx * Z) (Cx + PowerSeries.X * (Cx * (Cx * W))) -
        seriesShuffle (PowerSeries.X * (Cx * (Cx * Z))) (Cx * W) := by
    dsimp only [Q, DyQ, Z, W, Cx]
    simp [seriesDeriv_seriesShuffle]
  have hDyQ_const : SeriesConstZero DyQ := by
    rw [hDyQ]
    exact seriesConstZero_sub
      (seriesConstZero_seriesShuffle_left (seriesConstZero_C_x _) _)
      (seriesConstZero_seriesShuffle_left (seriesConstZero_X_mul (seriesConstZero_C_x _)) _)
  have hDy_DyQ : seriesDeriv .y DyQ = 0 := by
    rw [hDyQ]
    dsimp only [Z, W, Cx]
    simp [seriesDeriv_seriesShuffle]
  set DxDyQ := seriesDeriv .x DyQ
  have hDxDyQ : DxDyQ =
      seriesShuffle Z (Cx + PowerSeries.X * (Cx * (Cx * W))) + Cx * Z +
        PowerSeries.X * seriesShuffle (Cx * Z) (Cx * W) -
        seriesShuffle (PowerSeries.X * (Cx * Z)) (Cx * W) -
        seriesShuffle (PowerSeries.X * (Cx * (Cx * Z))) W := by
    dsimp only [DxDyQ]
    rw [hDyQ]
    dsimp only [Z, W, Cx]
    simp only [map_sub, map_add, seriesDeriv_seriesShuffle, seriesDeriv_x_C_x,
      seriesDeriv_X_mul, seriesDeriv_C, derivLetter_x_x, map_one]
    rw [seriesShuffle_one_right, seriesShuffle_X_mul_right, seriesShuffle_X_mul_right]
    abel
  have hDxDyQ_const : SeriesConstZero DxDyQ := by
    rw [hDxDyQ]
    have hCx1 : SeriesConstZero Cx := by simpa only [mul_one] using seriesConstZero_C_x 1
    refine seriesConstZero_sub (seriesConstZero_sub (seriesConstZero_add
      (seriesConstZero_add
        (seriesConstZero_seriesShuffle_right _ (seriesConstZero_add hCx1
          (seriesConstZero_X_mul (seriesConstZero_C_x _))))
        (seriesConstZero_C_x _))
      (seriesConstZero_X_mul (seriesConstZero_seriesShuffle_left (seriesConstZero_C_x _) _)))
      (seriesConstZero_seriesShuffle_left (seriesConstZero_X_mul (seriesConstZero_C_x _)) _))
      (seriesConstZero_seriesShuffle_left (seriesConstZero_X_mul (seriesConstZero_C_x _)) _)
  have hDy_DxDyQ : seriesDeriv .y DxDyQ = 0 := by
    rw [hDxDyQ]
    dsimp only [Z, W, Cx]
    simp only [map_sub, map_add, seriesDeriv_seriesShuffle, seriesDeriv_y_z3Series,
      seriesDeriv_y_C_x, seriesDeriv_y_wSeries, seriesDeriv_X_mul, seriesDeriv_C,
      derivLetter_y_x, map_zero, LinearMap.zero_apply, mul_zero, add_zero, zero_add]
    rw [seriesShuffle_X_mul_left, seriesShuffle_X_mul_left, seriesShuffle_X_mul_right]
    abel
  have hDx_DxDyQ : seriesDeriv .x DxDyQ = (2 : ℚ) • Z - PowerSeries.X * Q := by
    rw [hDxDyQ]
    dsimp only [Z, W, Cx]
    simp only [map_sub, map_add, seriesDeriv_seriesShuffle, seriesDeriv_x_z3Series,
      seriesDeriv_x_C_x, seriesDeriv_x_wSeries, seriesDeriv_X_mul, seriesDeriv_C,
      derivLetter_x_x, map_one, map_zero, LinearMap.zero_apply, zero_add, add_zero]
    have h1 : seriesShuffle z3Series 1 = z3Series := seriesShuffle_one_right z3Series
    rw [h1, seriesShuffle_X_mul_left, seriesShuffle_X_mul_left, seriesShuffle_X_mul_right]
    have h2 : z3Series + z3Series = (2 : ℚ) • z3Series := (two_smul ℚ z3Series).symm
    have hQ_X : PowerSeries.X * Q =
        PowerSeries.X * seriesShuffle (PowerSeries.C hoffmanX * z3Series) wSeries -
          PowerSeries.X * seriesShuffle z3Series (PowerSeries.C hoffmanX * wSeries) := by
      simp [Q, Z, W, Cx, mul_sub]
    rw [hQ_X, ← h2, mul_add]
    abel
  have hQ_rel : (1 + PowerSeries.X * PowerSeries.C (hoffmanZ 3)) * Q =
      PowerSeries.C (hoffmanZ 3) * ((2 : ℚ) • Z) := by
    have hQ1 : Q = Cy * DyQ := by
      have h := eq_of_seriesConstZero hQ_const
      rwa [hDx_Q, mul_zero, zero_add] at h
    have hQ2 : DyQ = Cx * DxDyQ := by
      have h := eq_of_seriesConstZero hDyQ_const
      rwa [hDy_DyQ, mul_zero, add_zero] at h
    have hQ3 : DxDyQ = Cx * ((2 : ℚ) • Z - PowerSeries.X * Q) := by
      have h := eq_of_seriesConstZero hDxDyQ_const
      rwa [hDy_DxDyQ, mul_zero, add_zero, hDx_DxDyQ] at h
    have hCz3 : Cy * (Cx * Cx) = PowerSeries.C (hoffmanZ 3) := by
      dsimp only [Cy, Cx]
      rw [← PowerSeries.C.map_mul, ← PowerSeries.C.map_mul, hoffmanZ_def,
        show (3 : ℕ) - 1 = 2 by rfl, sq]
    have hQ_eq : Q = PowerSeries.C (hoffmanZ 3) * ((2 : ℚ) • Z) -
        PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * Q) := by
      calc
        Q = Cy * (Cx * (Cx * ((2 : ℚ) • Z - PowerSeries.X * Q))) := by
          conv_lhs => rw [hQ1, hQ2, hQ3]
        _ = (Cy * (Cx * Cx)) * ((2 : ℚ) • Z - PowerSeries.X * Q) := by simp only [mul_assoc]
        _ = PowerSeries.C (hoffmanZ 3) * ((2 : ℚ) • Z) -
              PowerSeries.C (hoffmanZ 3) * (PowerSeries.X * Q) := by rw [hCz3, mul_sub]
        _ = PowerSeries.C (hoffmanZ 3) * ((2 : ℚ) • Z) -
              PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * Q) := by
          congr 1; rw [← mul_assoc, ← PowerSeries.X_mul, mul_assoc]
    rw [add_mul, one_mul, mul_assoc]
    exact add_eq_of_eq_sub hQ_eq
  have hQ_sol : Q = (2 : ℚ) • (PowerSeries.C (hoffmanZ 3) * z3EvenSeries) := by
    refine left_cancel_one_add_X_z3 ?_
    rw [hQ_rel, mul_smul_comm, mul_smul_comm]
    congr 1
    have hcomm : PowerSeries.C (hoffmanZ 3) *
          ((1 + PowerSeries.X * PowerSeries.C (hoffmanZ 3)) * z3EvenSeries) =
        (1 + PowerSeries.X * PowerSeries.C (hoffmanZ 3)) *
          (PowerSeries.C (hoffmanZ 3) * z3EvenSeries) := by
      simp only [add_mul, mul_add, one_mul, ← mul_assoc]
      congr 1
      rw [← PowerSeries.X_mul (φ := PowerSeries.C (hoffmanZ 3))]
    rw [← hcomm, one_add_X_z3_mul_z3EvenSeries]
  have hQ_Cy : Q = Cy * DyQ := by
    have h := eq_of_seriesConstZero hQ_const
    rwa [hDx_Q, mul_zero, zero_add] at h
  have hDyQ_sol : DyQ = (2 : ℚ) • (Cx * (Cx * z3EvenSeries)) := by
    have hCz3 : PowerSeries.C (hoffmanZ 3) = Cy * (Cx * Cx) := by
      dsimp only [Cy, Cx]
      rw [← PowerSeries.C.map_mul, ← PowerSeries.C.map_mul, hoffmanZ_def,
        show (3 : ℕ) - 1 = 2 by rfl, sq]
    have hmul : Cy * DyQ = Cy * ((2 : ℚ) • (Cx * (Cx * z3EvenSeries))) := by
      rw [← hQ_Cy, hQ_sol, mul_smul_comm, hCz3, mul_assoc, mul_assoc]
    have hd := congrArg (seriesDeriv .y) hmul
    dsimp only [Cy] at hd
    simpa only [seriesDeriv_y_C_y] using hd
  set P := (1 - PowerSeries.X * PowerSeries.C (hoffmanZ 3)) * S
  have hP_eq : P = S - PowerSeries.X * (PowerSeries.C (hoffmanZ 3) * S) := by
    dsimp only [P]; rw [sub_mul, one_mul, mul_assoc]
  have hP_const : SeriesConstZero P := by
    rw [hP_eq]
    exact seriesConstZero_sub hS_const
      (seriesConstZero_X_mul (fun n ↦ by
        rw [PowerSeries.coeff_C_mul, hoffmanZ_def, mul_assoc, coeff_one_hoffmanY_mul]))
  have hDx_P : seriesDeriv .x P = 0 := by
    rw [hP_eq, map_sub, hDx_S, seriesDeriv_X_mul, seriesDeriv_x_C_z3_mul, mul_zero, sub_zero]
  set G := seriesDeriv .y P
  have hG_eq : G = DyS - PowerSeries.X * (Cx * (Cx * S)) := by
    simp only [G, hP_eq, map_sub, seriesDeriv_X_mul, seriesDeriv_y_C_z3_mul]
    rfl
  have hG_const : SeriesConstZero G := by
    rw [hG_eq]
    exact seriesConstZero_sub hDyS_const (seriesConstZero_X_mul (seriesConstZero_C_x _))
  have hDy_G : seriesDeriv .y G = (4 : ℚ) • (Cx * (Cx * z3EvenSeries)) := by
    rw [hG_eq, map_sub, seriesDeriv_X_mul, seriesDeriv_y_C_x, mul_zero, sub_zero, hDyS]
    dsimp only [Z, W, Cx]
    simp only [map_sub, map_add, seriesDeriv_seriesShuffle, seriesDeriv_y_C_z2_mul,
      seriesDeriv_y_C_x, seriesDeriv_y_wSeries, seriesDeriv_y_z3Series, seriesDeriv_X_mul,
      seriesDeriv_C, derivLetter_y_x, map_zero, LinearMap.zero_apply, mul_zero, zero_add, add_zero]
    have h2 :
        seriesShuffle (PowerSeries.C hoffmanX * z3Series) (PowerSeries.C hoffmanX) +
            seriesShuffle (PowerSeries.C hoffmanX * z3Series)
              (PowerSeries.X * (PowerSeries.C hoffmanX * (PowerSeries.C hoffmanX * wSeries))) +
          (seriesShuffle (PowerSeries.C hoffmanX * z3Series) (PowerSeries.C hoffmanX) +
            seriesShuffle (PowerSeries.C hoffmanX * z3Series)
              (PowerSeries.X * (PowerSeries.C hoffmanX * (PowerSeries.C hoffmanX * wSeries)))) -
          seriesShuffle (PowerSeries.X * (PowerSeries.C hoffmanX *
            (PowerSeries.C hoffmanX * z3Series))) (PowerSeries.C hoffmanX * wSeries) -
          seriesShuffle (PowerSeries.X * (PowerSeries.C hoffmanX *
            (PowerSeries.C hoffmanX * z3Series))) (PowerSeries.C hoffmanX * wSeries) =
        (2 : ℚ) • DyQ := by
      rw [hDyQ]
      dsimp only [Z, W, Cx]
      rw [map_add, smul_sub, two_smul, two_smul]
      abel
    rw [h2, hDyQ_sol, smul_smul]
    dsimp only [Cx]
    norm_num
  have hDx_G_eq : seriesDeriv .x G =
      PowerSeries.C (hoffmanZ 2) * Z +
        PowerSeries.X * (seriesShuffle (PowerSeries.C (hoffmanZ 2) * Z) (Cx * W) -
          seriesShuffle (Cx * Z) (PowerSeries.C (hoffmanZ 2) * W) - Cx * S) := by
    rw [hG_eq, map_sub, seriesDeriv_X_mul, seriesDeriv_x_C_x, hDyS]
    dsimp only [Z, W, Cx]
    simp only [map_sub, map_add, seriesDeriv_seriesShuffle, seriesDeriv_x_C_x,
      seriesDeriv_x_C_z2_mul, seriesDeriv_x_wSeries, seriesDeriv_x_z3Series, seriesDeriv_X_mul,
      seriesDeriv_C, derivLetter_x_x, map_one, map_zero, LinearMap.zero_apply, zero_add, add_zero]
    have h1 : seriesShuffle (PowerSeries.C (hoffmanZ 2) * z3Series) 1 =
        PowerSeries.C (hoffmanZ 2) * z3Series :=
      seriesShuffle_one_right _
    rw [h1, seriesShuffle_X_mul_right, seriesShuffle_X_mul_left]
    simp only [mul_sub]
    abel
  have hDx_G_const : SeriesConstZero (seriesDeriv .x G) := by
    rw [hDx_G_eq]
    refine seriesConstZero_add (fun n ↦ by
        rw [PowerSeries.coeff_C_mul, hoffmanZ_def, pow_one, mul_assoc, coeff_one_hoffmanY_mul])
      (seriesConstZero_X_mul (seriesConstZero_sub
        (seriesConstZero_sub (seriesConstZero_seriesShuffle_right _ (seriesConstZero_C_x _))
          (seriesConstZero_seriesShuffle_left (seriesConstZero_C_x _) _))
        (seriesConstZero_C_x _)))
  have hDx_Dx_G : seriesDeriv .x (seriesDeriv .x G) = 0 := by
    rw [hDx_G_eq]
    dsimp only [Z, W, Cx, S]
    simp [seriesDeriv_seriesShuffle]
  have hDy_Dx_G : seriesDeriv .y (seriesDeriv .x G) = Cx * Z := by
    rw [hDx_G_eq]
    dsimp only [Z, W, Cx]
    rw [map_add, seriesDeriv_y_C_z2_mul, seriesDeriv_X_mul, map_sub, map_sub,
      seriesDeriv_seriesShuffle, seriesDeriv_seriesShuffle, seriesDeriv_y_C_z2_mul,
      seriesDeriv_y_C_x]
    simp
  have hDx_G : seriesDeriv .x G = PowerSeries.C (hoffmanZ 2) * Z := by
    have hCz2 : Cy * Cx = PowerSeries.C (hoffmanZ 2) := by
      dsimp only [Cy, Cx]
      rw [← PowerSeries.C.map_mul, hoffmanZ_def, pow_one]
    have h := eq_of_seriesConstZero hDx_G_const
    rw [hDx_Dx_G, hDy_Dx_G, mul_zero, zero_add, ← mul_assoc, hCz2] at h
    exact h
  have hG_sol : G = Cx * (PowerSeries.C (hoffmanZ 2) * Z) +
      Cy * ((4 : ℚ) • (Cx * (Cx * z3EvenSeries))) := by
    have h := eq_of_seriesConstZero hG_const
    rwa [hDx_G, hDy_G] at h
  have hP_sol : P = PowerSeries.C (hoffmanZ 2 * hoffmanZ 2) * Z +
      (4 : ℚ) • (Cy * PowerSeries.C (hoffmanZ 3) * z3EvenSeries) := by
    have hCz2 : Cy * Cx = PowerSeries.C (hoffmanZ 2) := by
      dsimp only [Cy, Cx]
      rw [← PowerSeries.C.map_mul, hoffmanZ_def, pow_one]
    have hCz3 : Cy * (Cx * Cx) = PowerSeries.C (hoffmanZ 3) := by
      dsimp only [Cy, Cx]
      rw [← PowerSeries.C.map_mul, ← PowerSeries.C.map_mul, hoffmanZ_def,
        show (3 : ℕ) - 1 = 2 by rfl, sq]
    have h := eq_of_seriesConstZero hP_const
    rw [hDx_P, mul_zero, zero_add] at h
    change P = Cy * G at h
    rw [h, hG_sol, mul_add, ← mul_assoc Cy Cx _, hCz2,
      ← mul_assoc (PowerSeries.C (hoffmanZ 2)), ← PowerSeries.C.map_mul]
    congr 1
    rw [mul_smul_comm, mul_smul_comm, ← mul_assoc Cx Cx z3EvenSeries,
      ← mul_assoc Cy (Cx * Cx) z3EvenSeries, hCz3, ← mul_assoc Cy]
  have hmul := congrArg (Z * ·) hP_sol
  dsimp only [P] at hmul
  rw [← mul_assoc, z3Series_mul_one_sub_X_z3, one_mul, mul_add, mul_smul_comm] at hmul
  simpa only [← mul_assoc] using hmul

private lemma hoffmanZ_pow_mul_hoffmanZ_mul_pow (a k b : ℕ) :
    hoffmanZ 3 ^ a * hoffmanZ k * hoffmanZ 3 ^ b =
      MonoidAlgebra.single
        (hoffmanWordOfIndex (List.replicate a 3 ++ [k] ++ List.replicate b 3)) 1 := by
  have hpow : ∀ n : ℕ, hoffmanZ 3 ^ n =
      MonoidAlgebra.single (hoffmanWordOfIndex (List.replicate n 3)) 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hz3 : hoffmanZ 3 = MonoidAlgebra.single (hoffmanWordOfIndex [3]) 1 := by
        rw [hoffmanZ_def, hoffmanY_def, hoffmanX_def, MonoidAlgebra.single_pow, one_pow,
          MonoidAlgebra.single_mul_single, one_mul, hoffmanWordOfIndex_cons,
          hoffmanWordOfIndex_nil, mul_one]
      rw [pow_succ', ih, hz3, MonoidAlgebra.single_mul_single, one_mul,
        ← hoffmanWordOfIndex_append, List.singleton_append, ← List.replicate_succ]
  have hzk : hoffmanZ k = MonoidAlgebra.single (hoffmanWordOfIndex [k]) 1 := by
    rw [hoffmanZ_def, hoffmanY_def, hoffmanX_def, MonoidAlgebra.single_pow, one_pow,
      MonoidAlgebra.single_mul_single, one_mul, hoffmanWordOfIndex_cons,
      hoffmanWordOfIndex_nil, mul_one]
  rw [hpow a, hzk, hpow b, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, one_mul, ← hoffmanWordOfIndex_append, ← hoffmanWordOfIndex_append]

private lemma seriesEval_seriesStuffle_coeff {F G : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanZero) (hG : ∀ n, G.coeff n ∈ HoffmanZero) (n : ℕ) :
    hoffmanEval mzv ((seriesStuffle F G).coeff n) =
      ∑ p ∈ Finset.antidiagonal n,
        hoffmanEval mzv (F.coeff p.1) * hoffmanEval mzv (G.coeff p.2) := by
  rw [coeff_seriesStuffle, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hoffmanEval_mzv_stuffle (hF p.1) (hG p.2)

private lemma seriesEval_seriesShuffle_coeff {F G : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanZero) (hG : ∀ n, G.coeff n ∈ HoffmanZero) (n : ℕ) :
    hoffmanEval mzv ((seriesShuffle F G).coeff n) =
      ∑ p ∈ Finset.antidiagonal n,
        hoffmanEval mzv (F.coeff p.1) * hoffmanEval mzv (G.coeff p.2) := by
  rw [coeff_seriesShuffle, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hoffmanEval_mzv_shuffle (hF p.1) (hG p.2)

/-- For every $m \in \mathbb{N}$,
$$\sum_{\alpha = 0}^{m - 1} \zeta(3_\alpha, 4, 3_{m - 1 - \alpha}) =
  4 \sum_{\substack{a + b = m \\ 2 \nmid b}} \zeta(3_a, 1, 3_b).$$ -/
theorem sum_mzv_three_four_three_eq (m : ℕ) :
    ∑ α ∈ Finset.range m, mzv (List.replicate α 3 ++ [4] ++ List.replicate (m - 1 - α) 3) =
      (4 : ℝ) * ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
        mzv (List.replicate a 3 ++ [1] ++ List.replicate (m - a) 3) := by
  cases m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Finset.range_one]
    have hfilt : Finset.filter (fun a ↦ ¬ 2 ∣ (0 - a)) {0} = ∅ := by
      ext a; simp
    rw [hfilt, Finset.sum_empty, mul_zero]
  | succ n =>
    set F := PowerSeries.C (hoffmanZ 2) * z3Series
    set G := PowerSeries.C (hoffmanZ 2) * wSeries
    have hZ0 := z3Series_mem_hoffmanZero
    have hW0 := wSeries_mem_hoffmanZero
    have hF0 := C_z2_mul_mem_hoffmanZero hZ0
    have hG0 := C_z2_mul_mem_hoffmanZero hW0
    have heq_eval :
        hoffmanEval mzv ((seriesStuffle F wSeries - seriesStuffle z3Series G).coeff n) =
          hoffmanEval mzv ((seriesShuffle F wSeries - seriesShuffle z3Series G).coeff n) := by
      rw [map_sub, map_sub, seriesEval_seriesStuffle_coeff hF0 hW0,
        seriesEval_seriesStuffle_coeff hZ0 hG0, map_sub, map_sub,
        seriesEval_seriesShuffle_coeff hF0 hW0, seriesEval_seriesShuffle_coeff hZ0 hG0]
    rw [series_stuffle_identity, series_shuffle_identity] at heq_eval
    have hCadd : z3Series * PowerSeries.C (hoffmanZ 4 + hoffmanZ 2 * hoffmanZ 2) * z3Series =
        z3Series * PowerSeries.C (hoffmanZ 4) * z3Series +
          z3Series * PowerSeries.C (hoffmanZ 2 * hoffmanZ 2) * z3Series := by
      rw [PowerSeries.C.map_add, mul_add, add_mul]
    rw [hCadd, map_add, map_add, map_add, map_add, PowerSeries.coeff_smul,
      map_smul, Rat.smul_def, Rat.cast_ofNat] at heq_eval
    have hcancel := add_left_cancel (by linarith :
      hoffmanEval mzv ((z3Series * PowerSeries.C (hoffmanZ 2 * hoffmanZ 2) * z3Series).coeff n) +
        hoffmanEval mzv ((z3Series * PowerSeries.C (hoffmanZ 4) * z3Series).coeff n) =
      hoffmanEval mzv ((z3Series * PowerSeries.C (hoffmanZ 2 * hoffmanZ 2) * z3Series).coeff n) +
        (4 : ℝ) * hoffmanEval mzv
          ((z3Series * PowerSeries.C hoffmanY * PowerSeries.C (hoffmanZ 3) * z3EvenSeries).coeff n))
    have hlhs :
        hoffmanEval mzv ((z3Series * PowerSeries.C (hoffmanZ 4) * z3Series).coeff n) =
          ∑ α ∈ Finset.range (n + 1),
            mzv (List.replicate α 3 ++ [4] ++ List.replicate (n + 1 - 1 - α) 3) := by
      rw [PowerSeries.coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα' : α ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
      rw [PowerSeries.coeff_mul_C, coeff_z3Series, coeff_z3Series,
        hoffmanZ_pow_mul_hoffmanZ_mul_pow α 4 (n - α),
        hoffmanEval_wordOfIndex mzv (fun c hc ↦ by
          simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
          rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega)]
      simp only [Nat.add_sub_cancel]
    have hrhs :
        hoffmanEval mzv
            ((z3Series * PowerSeries.C hoffmanY *
              PowerSeries.C (hoffmanZ 3) * z3EvenSeries).coeff n) =
          ∑ a ∈ (Finset.range (n + 1 + 1)).filter (fun a ↦ ¬ 2 ∣ (n + 1 - a)),
            mzv (List.replicate a 3 ++ [1] ++ List.replicate (n + 1 - a) 3) := by
      have hy1 : hoffmanY = hoffmanZ 1 := by simp [hoffmanZ_def]
      rw [PowerSeries.coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hfilter :
          Finset.filter (fun a ↦ ¬ 2 ∣ (n + 1 - a)) (Finset.range (n + 2)) =
            Finset.filter (fun a ↦ Even (n - a)) (Finset.range (n + 1)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, Nat.dvd_iff_mod_eq_zero]
        constructor
        · rintro ⟨ha, hnd⟩
          have han : a ≤ n := by
            by_contra hgt
            have ha1 : a = n + 1 := by omega
            subst ha1
            simp at hnd
          refine ⟨Nat.lt_succ_of_le han, ?_⟩
          rw [Nat.even_iff]
          omega
        · rintro ⟨ha, hev⟩
          refine ⟨by omega, ?_⟩
          rw [Nat.even_iff] at hev
          omega
      rw [hfilter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C, coeff_z3Series, coeff_z3EvenSeries]
      split_ifs with hev
      · rw [hy1, mul_assoc, ← pow_succ', hoffmanZ_pow_mul_hoffmanZ_mul_pow a 1 (n - a + 1),
          hoffmanEval_wordOfIndex mzv (fun c hc ↦ by
            simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
            rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega),
          show n - a + 1 = n + 1 - a by omega]
      · simp
    rw [← hlhs, ← hrhs]
    exact hcancel

end ThreeOneThreePeriod

end Papers.arxiv_2309_06925
