module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v2),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Papers.arxiv_2305_19794.Defs

/-!
# Dimension-Free Euclidean Space and Quotient Space `\Omega`

Formalizes the first half of Section 5.1 of Daizhan Cheng, *From DK-STP to Non-square General
Linear Algebras and General Linear Groups*, `arXiv:2305.19794v2`
(`DKSTP-2.tex`, lines 1124–1185), under standard Lean axioms.

## Main declarations

* `DimFreeVec`, `vecAdd`, `vecSub`, `vecNeg`, `vecSmul`, `embedVec`, `vvInner`, `vvNorm`, `vvDist`,
  `dimFreeEquiv`, `dimFreeSetoid`: dimension-free Euclidean space `\mathbb{R}^\infty`, pseudo-vector
  space operations, common-multiple refinement embeddings, inner product, norm, pseudo-metric, and
  equivalence relation `x \leftrightarrow y`.
* `Omega`, `Omega.mk`, `Omega.ind`, `Omega.mk_eq_iff`, `omegaCore`, `omega_t2Space`: Hausdorff
  inner-product quotient `\Omega = \mathbb{R}^\infty / \leftrightarrow`.

## Source correspondence

* Section 5.1 (`\label{d7.1.1}`, eqs. `(7.1.1)`–`(7.1.7)`): `DimFreeVec`,
  `vecAdd`, `vecSub`, `vecNeg`, `vecSmul`, `vvInner`, `vvNorm`, `vvDist`, `dimFreeEquiv`, `Omega`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix

private lemma pnat_lcm_mul_div_left (m n : ℕ+) :
    (m : ℕ) * (Nat.lcm m n / m) = Nat.lcm m n :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_left (m : ℕ) (n : ℕ))
private lemma pnat_lcm_mul_div_right (m n : ℕ+) :
    (n : ℕ) * (Nat.lcm m n / n) = Nat.lcm m n :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_right (m : ℕ) (n : ℕ))

/-! ### 1. Dimension-free Euclidean space `\mathbb{R}^\infty` and quotient `\Omega` -/

section DimFreeSpace

/-- The dimension-free Euclidean space `\mathbb{R}^\infty = \bigcup_{n=1}^\infty \mathbb{R}^n`. -/
abbrev DimFreeVec : Type := Σ n : ℕ+, Fin n → ℝ
/-- Construct a `DimFreeVec` from a positive dimension `n` and vector `v : Fin n → ℝ`. -/
abbrev DimFreeVec.mk (n : ℕ+) (v : Fin n → ℝ) : DimFreeVec := ⟨n, v⟩
/-- Dimension `n ∈ \mathbb{N}_+` of `x : DimFreeVec`. -/
abbrev DimFreeVec.dim (x : DimFreeVec) : ℕ+ := x.1
/-- Coordinate vector `Fin x.dim → ℝ` of `x : DimFreeVec`. -/
abbrev DimFreeVec.vec (x : DimFreeVec) : Fin x.dim → ℝ := x.2

/-- Extensionality for `DimFreeVec` up to equal underlying dimensions. -/
theorem dimFreeVec_ext {m n : ℕ+} {u : Fin m → ℝ} {v : Fin n → ℝ}
    (h : (m : ℕ) = (n : ℕ)) (hv : ∀ i : Fin m, u i = v (Fin.cast h i)) :
    (⟨m, u⟩ : DimFreeVec) = ⟨n, v⟩ := by
  have hm : m = n := PNat.eq h
  subst hm; congr 1; funext i; exact hv i

/-- Embed `x : DimFreeVec` into `Fin T → ℝ` by block replication whenever `(x.1 : ℕ) ∣ T`. -/
def embedVec (x : DimFreeVec) {T : ℕ} (hmT : (x.1 : ℕ) ∣ T) (i : Fin T) : ℝ :=
  x.2 ⟨i.1 / (T / (x.1 : ℕ)), by
    have hq : 0 < T / (x.1 : ℕ) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hmT) x.1.pos
    exact (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_div_cancel' hmT]; exact i.isLt)⟩

/-- Coordinate formula for `embedVec`. -/
@[simp] theorem embedVec_apply (x : DimFreeVec) {T : ℕ} (hmT : (x.1 : ℕ) ∣ T) (i : Fin T) :
    embedVec x hmT i = x.2 ⟨i.1 / (T / (x.1 : ℕ)), by
      have hq : 0 < T / (x.1 : ℕ) :=
        Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hmT) x.1.pos
      exact (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_div_cancel' hmT]; exact i.isLt)⟩ := by
  rfl

/-- Self-embedding `embedVec x (dvd_refl (x.1 : ℕ)) = x.2`. -/
theorem embedVec_self (x : DimFreeVec) (i : Fin x.1) :
    embedVec x (dvd_refl (x.1 : ℕ)) i = x.2 i := by
  rw [embedVec_apply]
  exact congrArg x.2 (Fin.ext (by dsimp only; rw [Nat.div_self x.1.pos, Nat.div_one]))

/-- Replication `x ⊗ \mathbf{1}_k` agrees with `embedVec x` up to `Fin.cast`. -/
theorem vecKronecker_ones_eq_embedVec (x : DimFreeVec) {k T : ℕ}
    (hT : (x.1 : ℕ) * k = T) (hmT : (x.1 : ℕ) ∣ T) (i : Fin T) :
    vecKronecker x.2 (onesVec k ℝ) (Fin.cast hT.symm i) = embedVec x hmT i := by
  have hk' : T / (x.1 : ℕ) = k := by rw [← hT]; exact Nat.mul_div_right k x.1.pos
  simp only [vecKronecker_apply, onesVec_apply, mul_one, embedVec_apply]
  exact congrArg x.2 (Fin.ext (by simp [Fin.divNat, hk']))

/-- Transitivity of `embedVec` across divisible dimensions `(x.1 : ℕ) ∣ a ∣ T`. -/
theorem embedVec_trans (x : DimFreeVec) {a T : ℕ} (hma : (x.1 : ℕ) ∣ a) (haT : a ∣ T)
    (i : Fin T) :
    embedVec x (hma.trans haT) i =
      embedVec x hma ⟨i.1 / (T / a), by
        have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 ↦ by
          rw [ha0, zero_dvd_iff] at haT
          exact Nat.not_lt_zero i.1 (haT ▸ i.isLt)
        have hc : 0 < T / a :=
          Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) haT) ha_pos
        exact (Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.mul_div_cancel' haT]; exact i.isLt)⟩ := by
  have hmul : (T / a) * (a / (x.1 : ℕ)) = T / (x.1 : ℕ) := by
    apply Nat.eq_of_mul_eq_mul_left x.1.pos
    calc (x.1 : ℕ) * ((T / a) * (a / (x.1 : ℕ)))
        = ((x.1 : ℕ) * (a / (x.1 : ℕ))) * (T / a) := by ring
      _ = a * (T / a) := by rw [Nat.mul_div_cancel' hma]
      _ = T := Nat.mul_div_cancel' haT
      _ = (x.1 : ℕ) * (T / (x.1 : ℕ)) := (Nat.mul_div_cancel' (hma.trans haT)).symm
  simp only [embedVec_apply]
  exact congrArg x.2 (Fin.ext (by
    change i.1 / (T / (x.1 : ℕ)) = (i.1 / (T / a)) / (a / (x.1 : ℕ))
    rw [Nat.div_div_eq_div_mul, hmul]))

private lemma sum_refine_eq_mul {a T : ℕ} (ha_pos : 0 < a) (haT : a ∣ T) (f : Fin a → ℝ) :
    (∑ i : Fin T, f ⟨i.1 / (T / a), by
      have hc : 0 < T / a :=
        Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) haT) ha_pos
      exact (Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.mul_div_cancel' haT]; exact i.isLt)⟩) =
      ((T / a : ℕ) : ℝ) * ∑ j : Fin a, f j := by
  set c := T / a; have hac : a * c = T := Nat.mul_div_cancel' haT
  rw [← (finCongr hac).sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (j : Fin a) (r : Fin c),
      f ⟨(finCongr hac (finProdFinEquiv (j, r))).1 / c, by
        have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
        exact (Nat.div_lt_iff_lt_mul hc).mpr
          (by simpa only [hac] using (finCongr hac (finProdFinEquiv (j, r))).isLt)⟩ = f j := by
    intro j r; refine congrArg f (Fin.ext ?_); dsimp only
    have hv : (finCongr hac (finProdFinEquiv (j, r))).1 = r.1 + c * j.1 := by
      simp [finProdFinEquiv, mul_comm]
    rw [hv, Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt),
      Nat.div_eq_of_lt r.isLt, zero_add]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ hterm j r]
  simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rfl

/-- Dimension-free addition `x \vec{+} y`. -/
def vecAdd (x y : DimFreeVec) : DimFreeVec :=
  ⟨⟨Nat.lcm x.1 y.1, Nat.lcm_pos x.1.pos y.1.pos⟩, fun i ↦
    vecKronecker x.2 (onesVec (Nat.lcm x.1 y.1 / x.1) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ))).symm i) +
    vecKronecker y.2 (onesVec (Nat.lcm x.1 y.1 / y.1) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ))).symm i)⟩
/-- Definitional expansion of `vecAdd`. -/
theorem vecAdd_def (x y : DimFreeVec) :
    vecAdd x y = ⟨⟨Nat.lcm x.1 y.1, Nat.lcm_pos x.1.pos y.1.pos⟩, fun i ↦
      vecKronecker x.2 (onesVec (Nat.lcm x.1 y.1 / x.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ))).symm i) +
      vecKronecker y.2 (onesVec (Nat.lcm x.1 y.1 / y.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ))).symm i)⟩ := by
  rfl
@[simp, grind =] theorem vecAdd_fst (x y : DimFreeVec) :
    (vecAdd x y).1 = ⟨Nat.lcm x.1 y.1, Nat.lcm_pos x.1.pos y.1.pos⟩ := by rfl
@[simp, grind =] theorem vecAdd_apply (x y : DimFreeVec) (i : Fin (Nat.lcm x.1 y.1)) :
    (vecAdd x y).2 (Fin.cast (congrArg (fun d : ℕ+ ↦ (d : ℕ)) (vecAdd_fst x y)).symm i) =
      vecKronecker x.2 (onesVec (Nat.lcm x.1 y.1 / x.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ))).symm i) +
      vecKronecker y.2 (onesVec (Nat.lcm x.1 y.1 / y.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ))).symm i) := by
  rfl

/-- Dimension-free subtraction `x \vec{-} y`. -/
def vecSub (x y : DimFreeVec) : DimFreeVec :=
  ⟨⟨Nat.lcm x.1 y.1, Nat.lcm_pos x.1.pos y.1.pos⟩, fun i ↦
    vecKronecker x.2 (onesVec (Nat.lcm x.1 y.1 / x.1) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ))).symm i) -
    vecKronecker y.2 (onesVec (Nat.lcm x.1 y.1 / y.1) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ))).symm i)⟩
/-- Definitional expansion of `vecSub`. -/
theorem vecSub_def (x y : DimFreeVec) :
    vecSub x y = ⟨⟨Nat.lcm x.1 y.1, Nat.lcm_pos x.1.pos y.1.pos⟩, fun i ↦
      vecKronecker x.2 (onesVec (Nat.lcm x.1 y.1 / x.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ))).symm i) -
      vecKronecker y.2 (onesVec (Nat.lcm x.1 y.1 / y.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ))).symm i)⟩ := by
  rfl
@[simp, grind =] theorem vecSub_fst (x y : DimFreeVec) :
    (vecSub x y).1 = ⟨Nat.lcm x.1 y.1, Nat.lcm_pos x.1.pos y.1.pos⟩ := by rfl
@[simp, grind =] theorem vecSub_apply (x y : DimFreeVec) (i : Fin (Nat.lcm x.1 y.1)) :
    (vecSub x y).2 (Fin.cast (congrArg (fun d : ℕ+ ↦ (d : ℕ)) (vecSub_fst x y)).symm i) =
      vecKronecker x.2 (onesVec (Nat.lcm x.1 y.1 / x.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ))).symm i) -
      vecKronecker y.2 (onesVec (Nat.lcm x.1 y.1 / y.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ))).symm i) := by
  rfl

/-- Dimension-free negation `-x`. -/
def vecNeg (x : DimFreeVec) : DimFreeVec := ⟨x.1, -x.2⟩
/-- Definitional expansion of `vecNeg`. -/
theorem vecNeg_def (x : DimFreeVec) : vecNeg x = ⟨x.1, -x.2⟩ := by rfl
@[simp, grind =] theorem vecNeg_fst (x : DimFreeVec) : (vecNeg x).1 = x.1 := by rfl
@[simp, grind =] theorem vecNeg_apply (x : DimFreeVec) (i : Fin x.1) :
    (vecNeg x).2 (Fin.cast (congrArg (fun d : ℕ+ ↦ (d : ℕ)) (vecNeg_fst x)).symm i) =
      -x.2 i := by rfl

/-- Dimension-free scalar multiplication `c \cdot x`. -/
def vecSmul (c : ℝ) (x : DimFreeVec) : DimFreeVec := ⟨x.1, c • x.2⟩
/-- Definitional expansion of `vecSmul`. -/
theorem vecSmul_def (c : ℝ) (x : DimFreeVec) : vecSmul c x = ⟨x.1, c • x.2⟩ := by rfl
@[simp, grind =] theorem vecSmul_fst (c : ℝ) (x : DimFreeVec) : (vecSmul c x).1 = x.1 := by rfl
@[simp, grind =] theorem vecSmul_apply (c : ℝ) (x : DimFreeVec) (i : Fin x.1) :
    (vecSmul c x).2 (Fin.cast (congrArg (fun d : ℕ+ ↦ (d : ℕ)) (vecSmul_fst c x)).symm i) =
      c * x.2 i := by rfl

private lemma embedVec_vecAdd (x y : DimFreeVec) {T : ℕ} (hx : (x.1 : ℕ) ∣ T)
    (hy : (y.1 : ℕ) ∣ T) (hxy : ((vecAdd x y).1 : ℕ) ∣ T) (i : Fin T) :
    embedVec (vecAdd x y) hxy i = embedVec x hx i + embedVec y hy i := by
  have hlcm : ((vecAdd x y).1 : ℕ) = Nat.lcm x.1 y.1 := rfl
  have h1 := embedVec_trans x (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) (hlcm ▸ hxy) i
  have h2 := embedVec_trans y (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ)) (hlcm ▸ hxy) i
  rw [embedVec_apply]
  have hadd : (vecAdd x y).2 ⟨i.1 / (T / ((vecAdd x y).1 : ℕ)), _⟩ =
      vecKronecker x.2 (onesVec (Nat.lcm x.1 y.1 / x.1) ℝ)
        (Fin.cast (pnat_lcm_mul_div_left x.1 y.1).symm ⟨i.1 / (T / Nat.lcm x.1 y.1), by
          rw [← hlcm]
          exact Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hxy]; exact i.isLt)⟩) +
      vecKronecker y.2 (onesVec (Nat.lcm x.1 y.1 / y.1) ℝ)
        (Fin.cast (pnat_lcm_mul_div_right x.1 y.1).symm ⟨i.1 / (T / Nat.lcm x.1 y.1), by
          rw [← hlcm]
          exact Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hxy]; exact i.isLt)⟩) :=
    rfl
  rw [hadd,
    vecKronecker_ones_eq_embedVec x (pnat_lcm_mul_div_left x.1 y.1) (Nat.dvd_lcm_left _ _),
    vecKronecker_ones_eq_embedVec y (pnat_lcm_mul_div_right x.1 y.1) (Nat.dvd_lcm_right _ _)]
  exact congrArg₂ (· + ·) h1.symm h2.symm

private lemma embedVec_vecSub (x y : DimFreeVec) {T : ℕ} (hx : (x.1 : ℕ) ∣ T)
    (hy : (y.1 : ℕ) ∣ T) (hxy : ((vecSub x y).1 : ℕ) ∣ T) (i : Fin T) :
    embedVec (vecSub x y) hxy i = embedVec x hx i - embedVec y hy i := by
  have hlcm : ((vecSub x y).1 : ℕ) = Nat.lcm x.1 y.1 := rfl
  have h1 := embedVec_trans x (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) (hlcm ▸ hxy) i
  have h2 := embedVec_trans y (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ)) (hlcm ▸ hxy) i
  rw [embedVec_apply]
  have hsub : (vecSub x y).2 ⟨i.1 / (T / ((vecSub x y).1 : ℕ)), _⟩ =
      vecKronecker x.2 (onesVec (Nat.lcm x.1 y.1 / x.1) ℝ)
        (Fin.cast (pnat_lcm_mul_div_left x.1 y.1).symm ⟨i.1 / (T / Nat.lcm x.1 y.1), by
          rw [← hlcm]
          exact Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hxy]; exact i.isLt)⟩) -
      vecKronecker y.2 (onesVec (Nat.lcm x.1 y.1 / y.1) ℝ)
        (Fin.cast (pnat_lcm_mul_div_right x.1 y.1).symm ⟨i.1 / (T / Nat.lcm x.1 y.1), by
          rw [← hlcm]
          exact Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hxy]; exact i.isLt)⟩) :=
    rfl
  rw [hsub,
    vecKronecker_ones_eq_embedVec x (pnat_lcm_mul_div_left x.1 y.1) (Nat.dvd_lcm_left _ _),
    vecKronecker_ones_eq_embedVec y (pnat_lcm_mul_div_right x.1 y.1) (Nat.dvd_lcm_right _ _)]
  exact congrArg₂ (· - ·) h1.symm h2.symm

private lemma embedVec_vecNeg (x : DimFreeVec) {T : ℕ} (hx : (x.1 : ℕ) ∣ T) (i : Fin T) :
    embedVec (vecNeg x) hx i = -embedVec x hx i := by
  simp [embedVec_apply, vecNeg_def]

private lemma embedVec_vecSmul (c : ℝ) (x : DimFreeVec) {T : ℕ} (hx : (x.1 : ℕ) ∣ T)
    (i : Fin T) : embedVec (vecSmul c x) hx i = c * embedVec x hx i := by
  simp [embedVec_apply, vecSmul_def]

/-- Dimension-free inner product `\langle x, y \rangle_{\cal V}`. -/
noncomputable def vvInner (x y : DimFreeVec) : ℝ :=
  ((Nat.lcm x.1 y.1 : ℕ) : ℝ)⁻¹ * vvStp x.2 y.2
/-- Definitional expansion of `vvInner`. -/
theorem vvInner_def (x y : DimFreeVec) :
    vvInner x y = ((Nat.lcm x.1 y.1 : ℕ) : ℝ)⁻¹ * vvStp x.2 y.2 := by rfl
/-- Dimension-free Euclidean norm `\|x\|_{\cal V} = \sqrt{\langle x, x \rangle_{\cal V}}`. -/
noncomputable def vvNorm (x : DimFreeVec) : ℝ := Real.sqrt (vvInner x x)
/-- Definitional expansion of `vvNorm`. -/
theorem vvNorm_def (x : DimFreeVec) : vvNorm x = Real.sqrt (vvInner x x) := by rfl
/-- Dimension-free distance `d_{\cal V}(x, y) = \|x \vec{-} y\|_{\cal V}`. -/
noncomputable def vvDist (x y : DimFreeVec) : ℝ := vvNorm (vecSub x y)
/-- Definitional expansion of `vvDist`. -/
theorem vvDist_def (x y : DimFreeVec) : vvDist x y = vvNorm (vecSub x y) := by rfl

/-- Refinement formula `\langle x, y \rangle_{\cal V} = \frac{1}{T} (x_T \cdot y_T)` for any
common multiple `T` of `x.dim` and `y.dim`. -/
theorem vvInner_eq_embedVec (x y : DimFreeVec) {T : ℕ} (hT : 0 < T) (hx : (x.1 : ℕ) ∣ T)
    (hy : (y.1 : ℕ) ∣ T) : vvInner x y = (T : ℝ)⁻¹ * (embedVec x hx ⬝ᵥ embedVec y hy) := by
  set a := Nat.lcm x.1 y.1
  have ha_pos : 0 < a := Nat.lcm_pos x.1.pos y.1.pos
  have haT : a ∣ T := Nat.lcm_dvd hx hy
  have hvv : vvStp x.2 y.2 =
      embedVec x (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) ⬝ᵥ
        embedVec y (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ)) := by
    rw [vvStp_def, dotProduct, dotProduct,
      ← (finCongr (pnat_lcm_mul_div_left x.1 y.1)).symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : (finCongr (pnat_lcm_mul_div_left x.1 y.1)).symm j =
        Fin.cast (pnat_lcm_mul_div_left x.1 y.1).symm j := rfl
    have hj2 : Fin.cast (lcm_mul_div_eq (x.1 : ℕ) (y.1 : ℕ))
        (Fin.cast (pnat_lcm_mul_div_left x.1 y.1).symm j) =
        Fin.cast (pnat_lcm_mul_div_right x.1 y.1).symm j := by ext; rfl
    rw [hj1, Function.comp_apply, hj2,
      vecKronecker_ones_eq_embedVec x (pnat_lcm_mul_div_left x.1 y.1) (Nat.dvd_lcm_left _ _),
      vecKronecker_ones_eq_embedVec y (pnat_lcm_mul_div_right x.1 y.1) (Nat.dvd_lcm_right _ _)]
  have hdot : embedVec x hx ⬝ᵥ embedVec y hy =
      ((T / a : ℕ) : ℝ) *
        (embedVec x (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) ⬝ᵥ
          embedVec y (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ))) := by
    rw [dotProduct, dotProduct]
    let f : Fin a → ℝ := fun j ↦
      embedVec x (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) j *
        embedVec y (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ)) j
    have hsum : ∀ i : Fin T, embedVec x hx i * embedVec y hy i =
        f ⟨i.1 / (T / a), (Nat.div_lt_iff_lt_mul (Nat.div_pos (Nat.le_of_dvd hT haT) ha_pos)).mpr
          (by rw [Nat.mul_div_cancel' haT]; exact i.isLt)⟩ := fun i ↦ by
      dsimp only [f]
      rw [embedVec_trans x (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) haT i,
        embedVec_trans y (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ)) haT i]
    rw [Finset.sum_congr rfl fun i _ ↦ hsum i]
    exact sum_refine_eq_mul ha_pos haT f
  have hc_ne : ((T / a : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hT haT) ha_pos).ne'
  have hT_eq : (T : ℝ) = (a : ℝ) * ((T / a : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' haT).symm
  rw [vvInner_def, hvv, hdot, hT_eq, mul_inv, mul_assoc, ← mul_assoc ((T / a : ℕ) : ℝ)⁻¹,
    inv_mul_cancel₀ hc_ne, one_mul]

/-- Symmetry of `vvInner`. -/
theorem vvInner_comm (x y : DimFreeVec) : vvInner x y = vvInner y x := by
  have hT : 0 < Nat.lcm x.1 y.1 := Nat.lcm_pos x.1.pos y.1.pos
  rw [vvInner_eq_embedVec x y hT (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _),
    vvInner_eq_embedVec y x hT (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _), dotProduct_comm]

/-- Self-inner product formula `\langle x, x \rangle_{\cal V} = \frac{1}{m} (x \cdot x)`. -/
theorem vvInner_self_eq (x : DimFreeVec) :
    vvInner x x = ((x.1 : ℕ) : ℝ)⁻¹ * (x.2 ⬝ᵥ x.2) := by
  have : NeZero (x.1 : ℕ) := ⟨x.1.pos.ne'⟩; rw [vvInner_def, Nat.lcm_self, vvStp_eq_dotProduct]

/-- Positive semidefiniteness `0 ≤ \langle x, x \rangle_{\cal V}`. -/
theorem vvInner_self_nonneg (x : DimFreeVec) : 0 ≤ vvInner x x := by
  rw [vvInner_self_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x.2 i))

/-- Characterization `\langle x, x \rangle_{\cal V} = 0 ↔ x.2 = 0`. -/
theorem vvInner_self_eq_zero (x : DimFreeVec) : vvInner x x = 0 ↔ x.2 = 0 := by
  rw [vvInner_self_eq, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero, or_iff_right x.1.pos.ne']
  exact ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_self_nonneg (x.2 j)).mp h i (Finset.mem_univ i)),
    fun h ↦ by simp [h]⟩

private lemma vvInner_zero_left (z : DimFreeVec) : vvInner ⟨1, 0⟩ z = 0 := by
  set T := Nat.lcm 1 z.1
  rw [vvInner_eq_embedVec ⟨1, 0⟩ z (Nat.lcm_pos Nat.one_pos z.1.pos) (one_dvd T)
    (Nat.dvd_lcm_right 1 z.1)]
  have h0 : embedVec ⟨1, 0⟩ (one_dvd T) = 0 := funext fun _ ↦ rfl
  rw [h0, zero_dotProduct, mul_zero]

/-- Left additivity `vvInner (vecAdd x y) z = vvInner x z + vvInner y z`. -/
theorem vvInner_add_left (x y z : DimFreeVec) :
    vvInner (vecAdd x y) z = vvInner x z + vvInner y z := by
  set T := Nat.lcm (Nat.lcm x.1 y.1) z.1
  have hT : 0 < T := Nat.lcm_pos (Nat.lcm_pos x.1.pos y.1.pos) z.1.pos
  have hx : (x.1 : ℕ) ∣ T := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hy : (y.1 : ℕ) ∣ T := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hxy : ((vecAdd x y).1 : ℕ) ∣ T := Nat.dvd_lcm_left _ _
  rw [vvInner_eq_embedVec (vecAdd x y) z hT hxy (Nat.dvd_lcm_right _ _),
    vvInner_eq_embedVec x z hT hx (Nat.dvd_lcm_right _ _),
    vvInner_eq_embedVec y z hT hy (Nat.dvd_lcm_right _ _)]
  have hadd : embedVec (vecAdd x y) hxy = embedVec x hx + embedVec y hy :=
    funext fun i ↦ embedVec_vecAdd x y hx hy hxy i
  rw [hadd, add_dotProduct, mul_add]

/-- Right additivity `vvInner x (vecAdd y z) = vvInner x y + vvInner x z`. -/
theorem vvInner_add_right (x y z : DimFreeVec) :
    vvInner x (vecAdd y z) = vvInner x y + vvInner x z := by
  rw [vvInner_comm, vvInner_add_left, vvInner_comm y x, vvInner_comm z x]

/-- Left negation `vvInner (vecNeg x) y = -vvInner x y`. -/
theorem vvInner_neg_left (x y : DimFreeVec) : vvInner (vecNeg x) y = -vvInner x y := by
  have hT : 0 < Nat.lcm x.1 y.1 := Nat.lcm_pos x.1.pos y.1.pos
  rw [vvInner_eq_embedVec (vecNeg x) y hT (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _),
    vvInner_eq_embedVec x y hT (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)]
  have hneg : embedVec (vecNeg x) (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) =
      -embedVec x (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) :=
    funext fun i ↦ embedVec_vecNeg x (Nat.dvd_lcm_left _ _) i
  rw [hneg, neg_dotProduct, mul_neg]

/-- Right negation `vvInner x (vecNeg y) = -vvInner x y`. -/
theorem vvInner_neg_right (x y : DimFreeVec) : vvInner x (vecNeg y) = -vvInner x y := by
  rw [vvInner_comm, vvInner_neg_left, vvInner_comm]

/-- Left subtraction `vvInner (vecSub x y) z = vvInner x z - vvInner y z`. -/
theorem vvInner_sub_left (x y z : DimFreeVec) :
    vvInner (vecSub x y) z = vvInner x z - vvInner y z := by
  set T := Nat.lcm (Nat.lcm x.1 y.1) z.1
  have hT : 0 < T := Nat.lcm_pos (Nat.lcm_pos x.1.pos y.1.pos) z.1.pos
  have hx : (x.1 : ℕ) ∣ T := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hy : (y.1 : ℕ) ∣ T := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hxy : ((vecSub x y).1 : ℕ) ∣ T := Nat.dvd_lcm_left _ _
  rw [vvInner_eq_embedVec (vecSub x y) z hT hxy (Nat.dvd_lcm_right _ _),
    vvInner_eq_embedVec x z hT hx (Nat.dvd_lcm_right _ _),
    vvInner_eq_embedVec y z hT hy (Nat.dvd_lcm_right _ _)]
  have hsub : embedVec (vecSub x y) hxy = embedVec x hx - embedVec y hy :=
    funext fun i ↦ embedVec_vecSub x y hx hy hxy i
  rw [hsub, sub_dotProduct, mul_sub]

/-- Right subtraction `vvInner x (vecSub y z) = vvInner x y - vvInner x z`. -/
theorem vvInner_sub_right (x y z : DimFreeVec) :
    vvInner x (vecSub y z) = vvInner x y - vvInner x z := by
  rw [vvInner_comm, vvInner_sub_left, vvInner_comm y x, vvInner_comm z x]

/-- Left scalar homogeneity `vvInner (vecSmul c x) y = c * vvInner x y`. -/
theorem vvInner_smul_left (c : ℝ) (x y : DimFreeVec) :
    vvInner (vecSmul c x) y = c * vvInner x y := by
  have hT : 0 < Nat.lcm x.1 y.1 := Nat.lcm_pos x.1.pos y.1.pos
  rw [vvInner_eq_embedVec (vecSmul c x) y hT (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _),
    vvInner_eq_embedVec x y hT (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)]
  have hsmul : embedVec (vecSmul c x) (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) =
      c • embedVec x (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)) :=
    funext fun i ↦ embedVec_vecSmul c x (Nat.dvd_lcm_left _ _) i
  rw [hsmul, smul_dotProduct, smul_eq_mul]; ring

/-- Right scalar homogeneity `vvInner x (vecSmul c y) = c * vvInner x y`. -/
theorem vvInner_smul_right (c : ℝ) (x y : DimFreeVec) :
    vvInner x (vecSmul c y) = c * vvInner x y := by
  rw [vvInner_comm, vvInner_smul_left, vvInner_comm]

/-- Nonnegativity `0 ≤ vvNorm x`. -/
@[simp] theorem vvNorm_nonneg (x : DimFreeVec) : 0 ≤ vvNorm x := Real.sqrt_nonneg _
/-- Squared norm identity `vvNorm x ^ 2 = vvInner x x`. -/
@[simp] theorem sq_vvNorm (x : DimFreeVec) : vvNorm x ^ 2 = vvInner x x :=
  Real.sq_sqrt (vvInner_self_nonneg x)

/-- Cauchy–Schwarz inequality `|vvInner x y| ≤ vvNorm x * vvNorm y`. -/
theorem abs_vvInner_le (x y : DimFreeVec) : |vvInner x y| ≤ vvNorm x * vvNorm y := by
  have hT : 0 < Nat.lcm x.1 y.1 := Nat.lcm_pos x.1.pos y.1.pos
  have hx := Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ)
  have hy := Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ)
  have hsq : vvInner x y ^ 2 ≤ vvInner x x * vvInner y y := by
    rw [vvInner_eq_embedVec x y hT hx hy, vvInner_eq_embedVec x x hT hx hx,
      vvInner_eq_embedVec y y hT hy hy]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (embedVec x hx) (embedVec y hy)
    simp only [dotProduct]
    calc (((Nat.lcm x.1 y.1 : ℕ) : ℝ)⁻¹ * ∑ i, embedVec x hx i * embedVec y hy i) ^ 2
        = ((Nat.lcm x.1 y.1 : ℕ) : ℝ)⁻¹ ^ 2 *
            (∑ i, embedVec x hx i * embedVec y hy i) ^ 2 := by ring
      _ ≤ ((Nat.lcm x.1 y.1 : ℕ) : ℝ)⁻¹ ^ 2 *
            ((∑ i, embedVec x hx i ^ 2) * ∑ i, embedVec y hy i ^ 2) := by gcongr
      _ = (((Nat.lcm x.1 y.1 : ℕ) : ℝ)⁻¹ * ∑ i, embedVec x hx i * embedVec x hx i) *
            (((Nat.lcm x.1 y.1 : ℕ) : ℝ)⁻¹ * ∑ i, embedVec y hy i * embedVec y hy i) := by
          simp_rw [sq]; ring
  rw [← Real.sqrt_sq_eq_abs, vvNorm_def, vvNorm_def, ← Real.sqrt_mul (vvInner_self_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

/-- Scalar homogeneity `vvNorm (vecSmul c x) = |c| * vvNorm x`. -/
theorem vvNorm_smul (c : ℝ) (x : DimFreeVec) : vvNorm (vecSmul c x) = |c| * vvNorm x := by
  rw [vvNorm_def, vvInner_smul_left, vvInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, vvNorm_def]

/-- Triangle inequality `vvNorm (vecAdd x y) ≤ vvNorm x + vvNorm y`. -/
theorem vvNorm_add_le (x y : DimFreeVec) : vvNorm (vecAdd x y) ≤ vvNorm x + vvNorm y := by
  refine nonneg_le_nonneg_of_sq_le_sq (add_nonneg (vvNorm_nonneg x) (vvNorm_nonneg y)) ?_
  calc vvNorm (vecAdd x y) * vvNorm (vecAdd x y)
      = vvInner (vecAdd x y) (vecAdd x y) := by rw [← sq, sq_vvNorm]
    _ = vvInner x x + 2 * vvInner x y + vvInner y y := by
        rw [vvInner_add_left, vvInner_add_right, vvInner_add_right, vvInner_comm y x]; ring
    _ ≤ vvNorm x ^ 2 + 2 * (vvNorm x * vvNorm y) + vvNorm y ^ 2 := by
        have hcs : vvInner x y ≤ vvNorm x * vvNorm y := (le_abs_self _).trans (abs_vvInner_le x y)
        rw [sq_vvNorm, sq_vvNorm]; linarith
    _ = (vvNorm x + vvNorm y) * (vvNorm x + vvNorm y) := by ring

/-- Nonnegativity `0 ≤ vvDist x y`. -/
@[simp] theorem vvDist_nonneg (x y : DimFreeVec) : 0 ≤ vvDist x y := vvNorm_nonneg _
/-- Self-distance `vvDist x x = 0`. -/
@[simp] theorem vvDist_self (x : DimFreeVec) : vvDist x x = 0 := by
  rw [vvDist_def, vvNorm_def, vvInner_sub_left]
  simp only [vvInner_sub_right, sub_self, Real.sqrt_zero]
/-- Symmetry `vvDist x y = vvDist y x`. -/
theorem vvDist_comm (x y : DimFreeVec) : vvDist x y = vvDist y x := by
  rw [vvDist_def, vvDist_def, vvNorm_def, vvNorm_def]; congr 1
  simp only [vvInner_sub_left, vvInner_sub_right]; rw [vvInner_comm y x]; ring
/-- Triangle inequality `vvDist x z ≤ vvDist x y + vvDist y z`. -/
theorem vvDist_triangle (x y z : DimFreeVec) : vvDist x z ≤ vvDist x y + vvDist y z := by
  have hsq : vvInner (vecSub x z) (vecSub x z) =
      vvInner (vecAdd (vecSub x y) (vecSub y z)) (vecAdd (vecSub x y) (vecSub y z)) := by
    simp only [vvInner_add_left, vvInner_add_right, vvInner_sub_left, vvInner_sub_right]; ring
  rw [vvDist_def, vvDist_def, vvDist_def, vvNorm_def, hsq]
  exact vvNorm_add_le (vecSub x y) (vecSub y z)

/-- Equivalence relation `x \leftrightarrow y` on `\mathbb{R}^\infty`: `(vecSub x y).2 = 0`. -/
def dimFreeEquiv (x y : DimFreeVec) : Prop := (vecSub x y).2 = 0
/-- Definitional expansion of `dimFreeEquiv`. -/
theorem dimFreeEquiv_def (x y : DimFreeVec) : dimFreeEquiv x y ↔ (vecSub x y).2 = 0 := Iff.rfl

/-- Characterization `dimFreeEquiv x y ↔ vvDist x y = 0`. -/
theorem dimFreeEquiv_iff_vvDist_eq_zero (x y : DimFreeVec) :
    dimFreeEquiv x y ↔ vvDist x y = 0 := by
  rw [dimFreeEquiv_def, vvDist_def, vvNorm_def, Real.sqrt_eq_zero (vvInner_self_nonneg _),
    vvInner_self_eq_zero]

/-- Reflexivity of `dimFreeEquiv`. -/
theorem dimFreeEquiv_refl (x : DimFreeVec) : dimFreeEquiv x x := by
  rw [dimFreeEquiv_iff_vvDist_eq_zero, vvDist_self]
/-- Symmetry of `dimFreeEquiv`. -/
theorem dimFreeEquiv_symm {x y : DimFreeVec} (h : dimFreeEquiv x y) : dimFreeEquiv y x := by
  rwa [dimFreeEquiv_iff_vvDist_eq_zero, vvDist_comm, ← dimFreeEquiv_iff_vvDist_eq_zero]
/-- Transitivity of `dimFreeEquiv`. -/
theorem dimFreeEquiv_trans {x y z : DimFreeVec} (hxy : dimFreeEquiv x y)
    (hyz : dimFreeEquiv y z) : dimFreeEquiv x z := by
  rw [dimFreeEquiv_iff_vvDist_eq_zero] at hxy hyz ⊢
  have hle := vvDist_triangle x y z; rw [hxy, hyz, add_zero] at hle
  exact le_antisymm hle (vvDist_nonneg x z)

/-- Setoid on `DimFreeVec` induced by `dimFreeEquiv`. -/
def dimFreeSetoid : Setoid DimFreeVec where
  r := dimFreeEquiv
  iseqv := ⟨dimFreeEquiv_refl, dimFreeEquiv_symm, dimFreeEquiv_trans⟩
/-- Definitional characterization of `dimFreeSetoid`. -/
@[simp] theorem dimFreeSetoid_iff (x y : DimFreeVec) :
    dimFreeSetoid.r x y ↔ dimFreeEquiv x y := Iff.rfl

/-- Functional criterion for `dimFreeEquiv`. -/
theorem dimFreeEquiv_of_vvInner_eq (x y : DimFreeVec)
    (h : ∀ z : DimFreeVec, vvInner x z = vvInner y z) : dimFreeEquiv x y := by
  rw [dimFreeEquiv_iff_vvDist_eq_zero, vvDist_def, vvNorm_def,
    Real.sqrt_eq_zero (vvInner_self_nonneg _), vvInner_sub_left]
  simp only [vvInner_sub_right]
  have hxx : vvInner x x = vvInner y x := h x
  have hxy : vvInner x y = vvInner y y := h y
  have hyx : vvInner y x = vvInner x y := vvInner_comm y x
  linarith

/-- Refinement criterion for `dimFreeEquiv`. -/
theorem dimFreeEquiv_of_embedVec {x y : DimFreeVec} {T : ℕ} (hT : 0 < T) (hx : (x.1 : ℕ) ∣ T)
    (hy : (y.1 : ℕ) ∣ T) (heq : embedVec x hx = embedVec y hy) : dimFreeEquiv x y := by
  refine dimFreeEquiv_of_vvInner_eq x y fun z ↦ ?_
  set T' := Nat.lcm T z.1
  have hT' : 0 < T' := Nat.lcm_pos hT z.1.pos
  have hTz : T ∣ T' := Nat.dvd_lcm_left T z.1
  rw [vvInner_eq_embedVec x z hT' (hx.trans hTz) (Nat.dvd_lcm_right _ _),
    vvInner_eq_embedVec y z hT' (hy.trans hTz) (Nat.dvd_lcm_right _ _)]
  congr 2; ext i; rw [embedVec_trans x hx hTz i, embedVec_trans y hy hTz i, heq]

/-- Replication equivalence `(x ⊗ \mathbf{1}_k) \leftrightarrow x`. -/
theorem dimFreeEquiv_vecKronecker_ones (x : DimFreeVec) (k : ℕ+) :
    dimFreeEquiv ⟨x.1 * k, vecKronecker x.2 (onesVec k ℝ)⟩ x := by
  refine dimFreeEquiv_of_embedVec (x.1 * k).pos (dvd_refl _) ⟨k, PNat.mul_coe x.1 k⟩ ?_
  ext i
  rw [← vecKronecker_ones_eq_embedVec x (PNat.mul_coe x.1 k).symm ⟨k, PNat.mul_coe x.1 k⟩ i]
  have hL : embedVec ⟨x.1 * k, vecKronecker x.2 (onesVec k ℝ)⟩ (dvd_refl _) i =
      (⟨x.1 * k, vecKronecker x.2 (onesVec k ℝ)⟩ : DimFreeVec).2 i :=
    embedVec_self ⟨x.1 * k, vecKronecker x.2 (onesVec k ℝ)⟩ i
  exact hL.trans (congrArg (vecKronecker x.2 (onesVec k ℝ)) (Fin.ext rfl))

/-- Inner product respects `dimFreeEquiv`. -/
theorem vvInner_congr {x₁ x₂ y₁ y₂ : DimFreeVec} (hx : dimFreeEquiv x₁ x₂)
    (hy : dimFreeEquiv y₁ y₂) : vvInner x₁ y₁ = vvInner x₂ y₂ := by
  rw [dimFreeEquiv_iff_vvDist_eq_zero, vvDist_def] at hx hy
  have h1 := abs_vvInner_le (vecSub x₁ x₂) y₁
  have h2 := abs_vvInner_le x₂ (vecSub y₁ y₂)
  rw [hx, zero_mul, abs_nonpos_iff, vvInner_sub_left, sub_eq_zero] at h1
  rw [hy, mul_zero, abs_nonpos_iff, vvInner_sub_right, sub_eq_zero] at h2
  exact h1.trans h2

/-- `vecAdd` respects `dimFreeEquiv`. -/
theorem vecAdd_congr {x₁ x₂ y₁ y₂ : DimFreeVec} (hx : dimFreeEquiv x₁ x₂)
    (hy : dimFreeEquiv y₁ y₂) : dimFreeEquiv (vecAdd x₁ y₁) (vecAdd x₂ y₂) :=
  dimFreeEquiv_of_vvInner_eq _ _ fun z ↦ by
    rw [vvInner_add_left, vvInner_add_left, vvInner_congr hx (dimFreeEquiv_refl z),
      vvInner_congr hy (dimFreeEquiv_refl z)]

/-- `vecNeg` respects `dimFreeEquiv`. -/
theorem vecNeg_congr {x₁ x₂ : DimFreeVec} (hx : dimFreeEquiv x₁ x₂) :
    dimFreeEquiv (vecNeg x₁) (vecNeg x₂) :=
  dimFreeEquiv_of_vvInner_eq _ _ fun z ↦ by
    rw [vvInner_neg_left, vvInner_neg_left, vvInner_congr hx (dimFreeEquiv_refl z)]

/-- `vecSub` respects `dimFreeEquiv`. -/
theorem vecSub_congr {x₁ x₂ y₁ y₂ : DimFreeVec} (hx : dimFreeEquiv x₁ x₂)
    (hy : dimFreeEquiv y₁ y₂) : dimFreeEquiv (vecSub x₁ y₁) (vecSub x₂ y₂) :=
  dimFreeEquiv_of_vvInner_eq _ _ fun z ↦ by
    rw [vvInner_sub_left, vvInner_sub_left, vvInner_congr hx (dimFreeEquiv_refl z),
      vvInner_congr hy (dimFreeEquiv_refl z)]

/-- `vecSmul` respects `dimFreeEquiv`. -/
theorem vecSmul_congr (c : ℝ) {x₁ x₂ : DimFreeVec} (hx : dimFreeEquiv x₁ x₂) :
    dimFreeEquiv (vecSmul c x₁) (vecSmul c x₂) :=
  dimFreeEquiv_of_vvInner_eq _ _ fun z ↦ by
    rw [vvInner_smul_left, vvInner_smul_left, vvInner_congr hx (dimFreeEquiv_refl z)]

/-- The Hausdorff inner-product quotient space `\Omega = \mathbb{R}^\infty / \leftrightarrow`. -/
structure Omega : Type where
  ofQuot ::
  /-- Underlying equivalence class in `Quotient dimFreeSetoid`. -/
  toQuot : Quotient dimFreeSetoid

/-- Canonical projection `\mathbb{R}^\infty \to \Omega`. -/
def Omega.mk (x : DimFreeVec) : Omega := Omega.ofQuot (Quotient.mk dimFreeSetoid x)
/-- Definitional expansion of `Omega.mk`. -/
theorem Omega.mk_def (x : DimFreeVec) :
    Omega.mk x = Omega.ofQuot (Quotient.mk dimFreeSetoid x) := by rfl
/-- Induction principle on `Omega`. -/
theorem Omega.ind {P : Omega → Prop} (h : ∀ x : DimFreeVec, P (Omega.mk x)) : ∀ q : Omega, P q
  | ⟨q⟩ => Quotient.ind (motive := fun q' ↦ P (Omega.ofQuot q')) h q
/-- Quotient equality characterization in `Omega`. -/
@[simp] theorem Omega.mk_eq_iff {x y : DimFreeVec} : Omega.mk x = Omega.mk y ↔ dimFreeEquiv x y :=
  ⟨fun h ↦ (dimFreeSetoid_iff x y).mp (Quotient.exact (congrArg Omega.toQuot h)),
   fun h ↦ congrArg Omega.ofQuot (Quotient.sound ((dimFreeSetoid_iff x y).mpr h))⟩
/-- Quotient soundness in `Omega`. -/
theorem Omega.sound {x y : DimFreeVec} (h : dimFreeEquiv x y) : Omega.mk x = Omega.mk y :=
  Omega.mk_eq_iff.mpr h

instance : Zero Omega where zero := Omega.mk ⟨1, 0⟩
instance : Add Omega where
  add a b := Omega.ofQuot (Quotient.lift₂ (fun x y ↦ Quotient.mk dimFreeSetoid (vecAdd x y))
    (fun _ _ _ _ hx hy ↦ Quotient.sound ((dimFreeSetoid_iff _ _).mpr
      (vecAdd_congr ((dimFreeSetoid_iff _ _).mp hx) ((dimFreeSetoid_iff _ _).mp hy))))
    a.toQuot b.toQuot)
instance : Sub Omega where
  sub a b := Omega.ofQuot (Quotient.lift₂ (fun x y ↦ Quotient.mk dimFreeSetoid (vecSub x y))
    (fun _ _ _ _ hx hy ↦ Quotient.sound ((dimFreeSetoid_iff _ _).mpr
      (vecSub_congr ((dimFreeSetoid_iff _ _).mp hx) ((dimFreeSetoid_iff _ _).mp hy))))
    a.toQuot b.toQuot)
instance : Neg Omega where
  neg a := Omega.ofQuot (Quotient.lift (fun x ↦ Quotient.mk dimFreeSetoid (vecNeg x))
    (fun _ _ hx ↦ Quotient.sound ((dimFreeSetoid_iff _ _).mpr
      (vecNeg_congr ((dimFreeSetoid_iff _ _).mp hx)))) a.toQuot)
instance : SMul ℝ Omega where
  smul c a := Omega.ofQuot (Quotient.lift (fun x ↦ Quotient.mk dimFreeSetoid (vecSmul c x))
    (fun _ _ hx ↦ Quotient.sound ((dimFreeSetoid_iff _ _).mpr
      (vecSmul_congr c ((dimFreeSetoid_iff _ _).mp hx)))) a.toQuot)

@[simp] theorem Omega.zero_eq_mk : (0 : Omega) = Omega.mk ⟨1, 0⟩ := by rfl
@[simp] theorem Omega.mk_add (x y : DimFreeVec) :
    Omega.mk x + Omega.mk y = Omega.mk (vecAdd x y) := by rfl
@[simp] theorem Omega.mk_sub (x y : DimFreeVec) :
    Omega.mk x - Omega.mk y = Omega.mk (vecSub x y) := by rfl
@[simp] theorem Omega.mk_neg (x : DimFreeVec) : -Omega.mk x = Omega.mk (vecNeg x) := by rfl
@[simp] theorem Omega.mk_smul (c : ℝ) (x : DimFreeVec) :
    c • Omega.mk x = Omega.mk (vecSmul c x) := by rfl

/-- Functional equality criterion in `Omega`. -/
theorem omega_eq_of_forall_vvInner {x y : DimFreeVec}
    (h : ∀ z : DimFreeVec, vvInner x z = vvInner y z) : Omega.mk x = Omega.mk y :=
  Omega.sound (dimFreeEquiv_of_vvInner_eq x y h)

instance : AddCommGroup Omega where
  add_assoc a b c := by
    induction a using Omega.ind; induction b using Omega.ind; induction c using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by simp only [vvInner_add_left]; ring
  zero_add a := by
    induction a using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by rw [vvInner_add_left, vvInner_zero_left, zero_add]
  add_zero a := by
    induction a using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by rw [vvInner_add_left, vvInner_zero_left, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by
      rw [vvInner_add_left, vvInner_neg_left, neg_add_cancel, vvInner_zero_left]
  add_comm a b := by
    induction a using Omega.ind; induction b using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by simp only [vvInner_add_left, add_comm]
  sub_eq_add_neg a b := by
    induction a using Omega.ind; induction b using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by
      simp only [vvInner_sub_left, vvInner_add_left, vvInner_neg_left, sub_eq_add_neg]

instance : Module ℝ Omega where
  one_smul a := by
    induction a using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by simp [vvInner_smul_left]
  mul_smul c d a := by
    induction a using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by simp [vvInner_smul_left, mul_assoc]
  smul_zero c := by
    rw [Omega.zero_eq_mk, Omega.mk_smul]
    exact omega_eq_of_forall_vvInner fun z ↦ by
      rw [vvInner_smul_left, vvInner_zero_left, mul_zero]
  smul_add c a b := by
    induction a using Omega.ind; induction b using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by
      simp only [vvInner_smul_left, vvInner_add_left, mul_add]
  add_smul c d a := by
    induction a using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by
      simp only [vvInner_add_left, vvInner_smul_left, add_mul]
  zero_smul a := by
    induction a using Omega.ind
    exact omega_eq_of_forall_vvInner fun z ↦ by
      rw [vvInner_smul_left, zero_mul, vvInner_zero_left]

noncomputable instance : Inner ℝ Omega where
  inner a b := Quotient.lift₂ vvInner (fun _ _ _ _ hx hy ↦ vvInner_congr
    ((dimFreeSetoid_iff _ _).mp hx) ((dimFreeSetoid_iff _ _).mp hy)) a.toQuot b.toQuot

@[simp] theorem Omega.inner_mk (x y : DimFreeVec) :
    @inner ℝ Omega _ (Omega.mk x) (Omega.mk y) = vvInner x y := by rfl

/-- Core inner-product space structure on `Omega`. -/
@[instance_reducible]
noncomputable def omegaCore : InnerProductSpace.Core ℝ Omega where
  inner := inner ℝ
  conj_inner_symm a b := by
    induction a using Omega.ind; induction b using Omega.ind; simp [vvInner_comm]
  re_inner_nonneg a := by
    induction a using Omega.ind; rw [Omega.inner_mk]; exact vvInner_self_nonneg _
  add_left a b c := by
    induction a using Omega.ind; induction b using Omega.ind; induction c using Omega.ind
    exact vvInner_add_left _ _ _
  smul_left a b r := by
    induction a using Omega.ind with | h x =>
    induction b using Omega.ind with | h y =>
    rw [show r • Omega.mk x = Omega.mk (vecSmul r x) from Omega.mk_smul r x,
      Omega.inner_mk, Omega.inner_mk, starRingEnd_apply, star_trivial, vvInner_smul_left]
  definite a ha := by
    induction a using Omega.ind with | h x =>
    rw [Omega.inner_mk] at ha; rw [Omega.zero_eq_mk]
    exact omega_eq_of_forall_vvInner fun z ↦ by
      have hle := abs_vvInner_le x z
      rw [vvNorm_def, ha, Real.sqrt_zero, zero_mul, abs_nonpos_iff] at hle
      rw [hle, vvInner_zero_left]

noncomputable instance : NormedAddCommGroup Omega := omegaCore.toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ Omega where
  norm_smul_le r a := by
    induction a using Omega.ind with | h x =>
    rw [show r • Omega.mk x = Omega.mk (vecSmul r x) from Omega.mk_smul r x]
    change Real.sqrt (inner ℝ (Omega.mk (vecSmul r x)) (Omega.mk (vecSmul r x))) ≤
      ‖r‖ * Real.sqrt (inner ℝ (Omega.mk x) (Omega.mk x))
    rw [Omega.inner_mk, Omega.inner_mk, ← vvNorm_def, ← vvNorm_def, vvNorm_smul]; rfl
  norm_sq_eq_re_inner a := by
    induction a using Omega.ind with | h x =>
    change (Real.sqrt (inner ℝ (Omega.mk x) (Omega.mk x))) ^ 2 =
      RCLike.re (inner ℝ (Omega.mk x) (Omega.mk x))
    rw [Omega.inner_mk, RCLike.re_to_real, Real.sq_sqrt (vvInner_self_nonneg x)]
  conj_inner_symm a b := by
    induction a using Omega.ind; induction b using Omega.ind; simp [vvInner_comm]
  add_left a b c := by
    induction a using Omega.ind; induction b using Omega.ind; induction c using Omega.ind
    exact vvInner_add_left _ _ _
  smul_left a b r := by
    induction a using Omega.ind with | h x =>
    induction b using Omega.ind with | h y =>
    rw [show r • Omega.mk x = Omega.mk (vecSmul r x) from Omega.mk_smul r x,
      Omega.inner_mk, Omega.inner_mk, starRingEnd_apply, star_trivial, vvInner_smul_left]

/-- Quotient norm `‖Omega.mk x‖ = vvNorm x`. -/
@[simp] theorem Omega.norm_mk (x : DimFreeVec) : ‖Omega.mk x‖ = vvNorm x := by
  change Real.sqrt (inner ℝ (Omega.mk x) (Omega.mk x)) = vvNorm x
  rw [Omega.inner_mk, vvNorm_def]
/-- Quotient distance `dist (Omega.mk x) (Omega.mk y) = vvDist x y`. -/
@[simp] theorem Omega.dist_mk (x y : DimFreeVec) : dist (Omega.mk x) (Omega.mk y) = vvDist x y := by
  rw [dist_eq_norm, Omega.mk_sub, Omega.norm_mk, vvDist_def]
/-- `Omega` is a Hausdorff (`T2Space`) normed inner-product space. -/
theorem omega_t2Space : T2Space Omega := inferInstance

end DimFreeSpace

end Papers.arxiv_2305_19794
