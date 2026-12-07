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

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Papers.arxiv_2305_19794.DimensionFreeSpace

/-!
# Monoid Action of Matrices on Dimension-Free Euclidean Space

Formalizes the second half of Section 5.1 of Daizhan Cheng, *From DK-STP to Non-square General
Linear Algebras and General Linear Groups*, `arXiv:2305.19794v2`
(`DKSTP-2.tex`, lines 1186–1232), under standard Lean axioms.

## Main declarations

* `CalM`, `calMMul`, `CalM.one`: monoid `({\cal M}, \ltimes)` of real matrices of arbitrary
  positive dimensions under first-type MM-STP.
* `mvStpAction`, `mvStpAction_vvNorm_le`, `mvStpAction_vvDist_le`, `omegaActionCLM`: left
  MV-STP-1 monoid action on `\mathbb{R}^\infty` and its induced continuous linear operator on the
  quotient inner-product space `\Omega`.
* `calMEquiv`, `calMSetoid`, `Sigma`, `sigmaAction`, `mvTrajectory`, `sigmaTrajectory`: matrix
  equivalence `A \sim B`, quotient monoid `\Sigma = {\cal M}/\sim`, well-defined continuous
  action on `\Omega`, and discrete S-system trajectories.

## Source correspondence

* Section 5.1 (`\label{7.1.701}`–`\label{7.1.11}`): `CalM`, `calMMul`, `CalM.one`,
  `mvStpAction`, `mvStpAction_assoc`, `one_mvStpAction`, `omegaActionCLM`, `calMEquiv`, `Sigma`,
  `sigmaAction`, `mvTrajectory`, `sigmaTrajectory`, `sigmaTrajectory_mk`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix

private lemma lcm_div_left_pos' {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < Nat.lcm a b / a :=
  Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos ha hb) (Nat.dvd_lcm_left a b)) ha
private lemma lcm_div_right_pos' {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < Nat.lcm a b / b :=
  Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos ha hb) (Nat.dvd_lcm_right a b)) hb
private lemma pnat_lcm_mul_div_left (m n : ℕ+) :
    (m : ℕ) * (Nat.lcm m n / m) = Nat.lcm m n :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_left (m : ℕ) (n : ℕ))
private lemma pnat_lcm_mul_div_right (m n : ℕ+) :
    (n : ℕ) * (Nat.lcm m n / n) = Nat.lcm m n :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_right (m : ℕ) (n : ℕ))

/-! ### Monoid action of `({\cal M}, \ltimes)` and `\Sigma` on `\mathbb{R}^\infty` and `\Omega` -/

section MonoidAction

/-- The universe of real matrices of arbitrary positive dimensions. -/
abbrev CalM : Type := Σ d : ℕ+ × ℕ+, Matrix (Fin d.1) (Fin d.2) ℝ
/-- Construct an element of `CalM`. -/
abbrev CalM.mk (m n : ℕ+) (A : Matrix (Fin m) (Fin n) ℝ) : CalM := ⟨(m, n), A⟩
/-- Row dimension of `A : CalM`. -/
abbrev CalM.rows (A : CalM) : ℕ+ := A.1.1
/-- Column dimension of `A : CalM`. -/
abbrev CalM.cols (A : CalM) : ℕ+ := A.1.2
/-- Underlying matrix of `A : CalM`. -/
abbrev CalM.mat (A : CalM) : Matrix (Fin A.rows) (Fin A.cols) ℝ := A.2

private lemma calM_ext {m₁ n₁ m₂ n₂ : ℕ+} {A : Matrix (Fin m₁) (Fin n₁) ℝ}
    {B : Matrix (Fin m₂) (Fin n₂) ℝ} (hm : (m₁ : ℕ) = m₂) (hn : (n₁ : ℕ) = n₂)
    (hAB : reindex (finCongr hm) (finCongr hn) A = B) :
    (⟨(m₁, n₁), A⟩ : CalM) = ⟨(m₂, n₂), B⟩ := by
  have hm' : m₁ = m₂ := PNat.eq hm
  have hn' : n₁ = n₂ := PNat.eq hn
  subst hm' hn'
  have hAB' : A = B := by simpa using hAB
  rw [hAB']

/-- MM-STP-1 multiplication `A \ltimes B` on `CalM`. -/
def calMMul (A B : CalM) : CalM :=
  ⟨(⟨A.1.1.1 * (Nat.lcm A.1.2.1 B.1.1.1 / A.1.2.1),
      Nat.mul_pos A.1.1.2 (lcm_div_left_pos' A.1.2.2 B.1.1.2)⟩,
    ⟨B.1.2.1 * (Nat.lcm A.1.2.1 B.1.1.1 / B.1.1.1),
      Nat.mul_pos B.1.2.2 (lcm_div_right_pos' A.1.2.2 B.1.1.2)⟩),
    mmStp1 A.2 B.2⟩
/-- Definitional expansion of `calMMul`. -/
theorem calMMul_def (A B : CalM) :
    calMMul A B =
      ⟨(⟨A.1.1.1 * (Nat.lcm A.1.2.1 B.1.1.1 / A.1.2.1),
          Nat.mul_pos A.1.1.2 (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.1.2.2 B.1.1.2)
            (Nat.dvd_lcm_left _ _)) A.1.2.2)⟩,
        ⟨B.1.2.1 * (Nat.lcm A.1.2.1 B.1.1.1 / B.1.1.1),
          Nat.mul_pos B.1.2.2 (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.1.2.2 B.1.1.2)
            (Nat.dvd_lcm_right _ _)) B.1.1.2)⟩),
        mmStp1 A.2 B.2⟩ := by rfl

/-- The identity element `E = 1 \in {\cal M}_{1\times 1}`. -/
def CalM.one : CalM := ⟨(1, 1), (1 : Matrix (Fin 1) (Fin 1) ℝ)⟩
/-- Definitional expansion of `CalM.one`. -/
theorem CalM.one_def : CalM.one = ⟨(1, 1), (1 : Matrix (Fin 1) (Fin 1) ℝ)⟩ := by rfl

/-- Left MV-STP-1 action `A \vec{\ltimes} x` of `CalM` on `DimFreeVec`. -/
def mvStpAction (A : CalM) (x : DimFreeVec) : DimFreeVec :=
  ⟨⟨A.1.1.1 * (Nat.lcm A.1.2.1 x.1.1 / A.1.2.1),
      Nat.mul_pos A.1.1.2 (lcm_div_left_pos' A.1.2.2 x.1.2)⟩,
    mvStp1 A.2 x.2⟩
/-- Definitional expansion of `mvStpAction`. -/
theorem mvStpAction_def (A : CalM) (x : DimFreeVec) :
    mvStpAction A x =
      ⟨⟨A.1.1.1 * (Nat.lcm A.1.2.1 x.1.1 / A.1.2.1),
          Nat.mul_pos A.1.1.2 (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.1.2.2 x.1.2)
            (Nat.dvd_lcm_left _ _)) A.1.2.2)⟩,
        mvStp1 A.2 x.2⟩ := by rfl
@[simp, grind =] theorem mvStpAction_fst (A : CalM) (x : DimFreeVec) :
    (mvStpAction A x).1.1 = A.1.1.1 * (Nat.lcm A.1.2.1 x.1.1 / A.1.2.1) := by rfl

/-- Associativity of `calMMul`. -/
theorem calMMul_assoc (A B C : CalM) : calMMul (calMMul A B) C = calMMul A (calMMul B C) := by
  dsimp only [calMMul]
  refine calM_ext (semiTensor_assoc_row_eq A.1.1.1 A.1.2.1 B.1.1.1 B.1.2.1 C.1.1.1)
    (semiTensor_assoc_col_eq A.1.2.1 B.1.1.1 B.1.2.1 C.1.1.1 C.1.2.1) ?_
  have h := semiTensor_assoc A.2 B.2 C.2
  rw [← mmStp1_eq_semiTensor, ← mmStp1_eq_semiTensor, ← mmStp1_eq_semiTensor,
    ← mmStp1_eq_semiTensor] at h
  exact h

private lemma mmStp1_one_right {m n : ℕ} (hn : 0 < n) (M : Matrix (Fin m) (Fin n) ℝ) :
    reindex (finCongr (by rw [Nat.lcm_one_right, Nat.div_self hn, mul_one]))
      (finCongr (by rw [Nat.lcm_one_right, Nat.div_one, one_mul]))
      (mmStp1 M (1 : Matrix (Fin 1) (Fin 1) ℝ)) = M := by
  have hd1 : Nat.lcm n 1 / n = 1 := by rw [Nat.lcm_one_right, Nat.div_self hn]
  have hd2 : Nat.lcm n 1 / 1 = n := by rw [Nat.lcm_one_right, Nat.div_one]
  let hr : m * (Nat.lcm n 1 / n) = m := by rw [hd1, mul_one]
  let hc : 1 * (Nat.lcm n 1 / 1) = n := by rw [hd2, one_mul]
  ext i j
  rw [reindex_apply, submatrix_apply, mmStp1_def]
  have h1 : kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin (Nat.lcm n 1 / 1)) (Fin (Nat.lcm n 1 / 1)) ℝ) = 1 := by
    ext a b
    have ha : a.1 < n := by simpa [hd2] using a.isLt
    have hb : b.1 < n := by simpa [hd2] using b.isLt
    simp [kroneckerReindex_apply, Matrix.one_apply, Fin.ext_iff, Fin.divNat, Fin.modNat,
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [h1, Matrix.mul_apply]
  let r₀ : Fin (n * (Nat.lcm n 1 / n)) := Fin.cast (lcm_mul_div_eq n 1).symm ((finCongr hc).symm j)
  rw [Finset.sum_eq_single r₀]
  · simp only [kroneckerReindex_apply, Matrix.one_apply, submatrix_apply, id_eq]
    have hcr : Fin.cast (lcm_mul_div_eq n 1) r₀ = (finCongr hc).symm j := Fin.ext rfl
    have hi_d : ((finCongr hr).symm i).divNat = i := by
      ext; simp [Fin.divNat, Nat.div_self hn]
    have hr_d : r₀.divNat = j := by
      ext; simp [Fin.divNat, Nat.div_self hn, r₀]
    have hm_eq : ((finCongr hr).symm i).modNat = r₀.modNat := by
      ext; simp [Fin.modNat, Nat.div_self hn, Nat.mod_one]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcr).elim, ite_eq_left_iff.mpr fun h ↦ (h hm_eq).elim,
      hi_d, hr_d, mul_one, mul_one]
  · intro r _ hne
    have hneq : Fin.cast (lcm_mul_div_eq n 1) r ≠ (finCongr hc).symm j := fun h ↦ by
      have hv : (Fin.cast (lcm_mul_div_eq n 1) r).1 = ((finCongr hc).symm j).1 :=
        congrArg Fin.val h
      exact hne (Fin.ext hv)
    simp only [submatrix_apply, id_eq, Matrix.one_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ (hneq h).elim, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mmStp1_one_left {m n : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin n) ℝ) :
    reindex (finCongr (by rw [Nat.lcm_one_left, Nat.div_one, one_mul]))
      (finCongr (by rw [Nat.lcm_one_left, Nat.div_self hm, mul_one]))
      (mmStp1 (1 : Matrix (Fin 1) (Fin 1) ℝ) M) = M := by
  have hd1 : Nat.lcm 1 m / 1 = m := by rw [Nat.lcm_one_left, Nat.div_one]
  have hd2 : Nat.lcm 1 m / m = 1 := by rw [Nat.lcm_one_left, Nat.div_self hm]
  let hr : 1 * (Nat.lcm 1 m / 1) = m := by rw [hd1, one_mul]
  let hc : n * (Nat.lcm 1 m / m) = n := by rw [hd2, mul_one]
  ext i j
  rw [reindex_apply, submatrix_apply, mmStp1_def]
  have h1 : kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin (Nat.lcm 1 m / 1)) (Fin (Nat.lcm 1 m / 1)) ℝ) = 1 := by
    ext a b
    have ha : a.1 < m := by simpa [hd1] using a.isLt
    have hb : b.1 < m := by simpa [hd1] using b.isLt
    simp [kroneckerReindex_apply, Matrix.one_apply, Fin.ext_iff, Fin.divNat, Fin.modNat,
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [h1, Matrix.mul_apply]
  let r₀ : Fin (1 * (Nat.lcm 1 m / 1)) := (finCongr hr).symm i
  rw [Finset.sum_eq_single r₀]
  · simp only [kroneckerReindex_apply, Matrix.one_apply, submatrix_apply, id_eq]
    have hcr : (finCongr hr).symm i = r₀ := rfl
    have hcast_d : (Fin.cast (lcm_mul_div_eq 1 m) r₀).divNat = i := by
      ext; simp [Fin.divNat, Nat.div_self hm, r₀]
    have hj_d : ((finCongr hc).symm j).divNat = j := by
      ext; simp [Fin.divNat, Nat.div_self hm]
    have hm_eq : (Fin.cast (lcm_mul_div_eq 1 m) r₀).modNat = ((finCongr hc).symm j).modNat := by
      ext; simp [Fin.modNat, Nat.div_self hm, Nat.mod_one]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcr).elim, ite_eq_left_iff.mpr fun h ↦ (h hm_eq).elim,
      hcast_d, hj_d]
    simp only [mul_one, one_mul]
  · intro r _ hne
    simp only [Matrix.one_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Right identity `calMMul A CalM.one = A`. -/
theorem calMMul_one (A : CalM) : calMMul A CalM.one = A := by
  rw [calMMul_def, CalM.one_def]
  refine calM_ext
    (by change (A.1.1 : ℕ) * (Nat.lcm (A.1.2 : ℕ) 1 / (A.1.2 : ℕ)) = (A.1.1 : ℕ)
        rw [Nat.lcm_one_right, Nat.div_self A.1.2.pos, mul_one])
    (by change 1 * (Nat.lcm (A.1.2 : ℕ) 1 / 1) = (A.1.2 : ℕ)
        rw [Nat.lcm_one_right, Nat.div_one, one_mul])
    (mmStp1_one_right A.1.2.2 A.2)

/-- Left identity `calMMul CalM.one A = A`. -/
theorem one_calMMul (A : CalM) : calMMul CalM.one A = A := by
  rw [calMMul_def, CalM.one_def]
  refine calM_ext
    (by change 1 * (Nat.lcm 1 (A.1.1 : ℕ) / 1) = (A.1.1 : ℕ)
        rw [Nat.lcm_one_left, Nat.div_one, one_mul])
    (by change (A.1.2 : ℕ) * (Nat.lcm 1 (A.1.1 : ℕ) / (A.1.1 : ℕ)) = (A.1.2 : ℕ)
        rw [Nat.lcm_one_left, Nat.div_self A.1.1.pos, mul_one])
    (mmStp1_one_left A.1.1.2 A.2)

instance : Monoid CalM where
  mul := calMMul
  one := CalM.one
  mul_assoc := calMMul_assoc
  one_mul := one_calMMul
  mul_one := calMMul_one

private lemma kroneckerReindex_one_one {a b : ℕ} :
    kroneckerReindex (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) =
      (1 : Matrix (Fin (a * b)) (Fin (a * b)) ℝ) := by
  ext i j
  simp only [kroneckerReindex_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.divNat ≠ j.divNat ∨ i.modNat ≠ j.modNat := by
      by_contra hnot; push Not at hnot
      exact h (finProdFinEquiv.symm.injective (Prod.ext hnot.1 hnot.2))
    rcases hne with hd | hm <;> simp [*]

private lemma kroneckerReindex_mul_one {a b c d : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) :
    kroneckerReindex (M * N) (1 : Matrix (Fin d) (Fin d) ℝ) =
      kroneckerReindex M (1 : Matrix (Fin d) (Fin d) ℝ) *
        kroneckerReindex N (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp only [kroneckerReindex_eq_submatrix_kronecker]
  rw [Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma kroneckerReindex_one_assoc {m n u v : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    reindex (finCongr (Nat.mul_assoc m u v)) (finCongr (Nat.mul_assoc n u v))
      (kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin u) (Fin u) ℝ))
        (1 : Matrix (Fin v) (Fin v) ℝ)) =
      kroneckerReindex A (1 : Matrix (Fin (u * v)) (Fin (u * v)) ℝ) := by
  rw [Matrix.kroneckerReindex_assoc, kroneckerReindex_one_one]

private lemma vecKronecker_ones_assoc {p u v : ℕ} (x : Fin p → ℝ) :
    vecKronecker (vecKronecker x (onesVec u ℝ)) (onesVec v ℝ) ∘
        Fin.cast (Nat.mul_assoc p u v).symm =
      vecKronecker x (onesVec (u * v) ℝ) := by
  ext i
  simp only [Function.comp_apply, vecKronecker_apply, onesVec_apply, mul_one]
  congr 1; ext; simp [Fin.divNat, Nat.div_div_eq_div_mul, mul_comm u v]

private lemma vecKronecker_mulVec_ones {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (v : Fin b → ℝ) :
    vecKronecker (M *ᵥ v) (onesVec c ℝ) =
      kroneckerReindex M (1 : Matrix (Fin c) (Fin c) ℝ) *ᵥ vecKronecker v (onesVec c ℝ) := by
  rw [kroneckerReindex_mulVec_vecKronecker, Matrix.one_mulVec]

private lemma kroneckerReindex_submatrix_cast_one {b b' c d : ℕ} (hb : b' = b)
    (N : Matrix (Fin b) (Fin c) ℝ) :
    kroneckerReindex (N.submatrix (Fin.cast hb) id) (1 : Matrix (Fin d) (Fin d) ℝ) =
      (kroneckerReindex N (1 : Matrix (Fin d) (Fin d) ℝ)).submatrix
        (Fin.cast (by rw [hb])) id := by
  subst hb; rfl

private lemma reindex_finCongr_eq_iff {a b c d : ℕ} (hab : a = b) (hcd : c = d)
    (M : Matrix (Fin a) (Fin c) ℝ) (N : Matrix (Fin b) (Fin d) ℝ) :
    reindex (finCongr hab) (finCongr hcd) M = N ↔
      M = reindex (finCongr hab.symm) (finCongr hcd.symm) N := by
  subst hab hcd; rfl

private lemma mvStp1_mmStp1_lhs {m n p q r a₁ b₁ c₁ d₁ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (x : Fin r → ℝ)
    (ha₁ : n * a₁ = p * b₁) (hqd : q * b₁ * c₁ = r * d₁) (h : n * (a₁ * c₁) = p * (b₁ * c₁)) :
    (kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin a₁) _ ℝ) *
        (kroneckerReindex B (1 : Matrix (Fin b₁) _ ℝ)).submatrix (Fin.cast ha₁) id)
        (1 : Matrix (Fin c₁) _ ℝ) *ᵥ
      (vecKronecker x (onesVec d₁ ℝ) ∘ Fin.cast hqd)) ∘ Fin.cast (Nat.mul_assoc m a₁ c₁).symm =
    kroneckerReindex A (1 : Matrix (Fin (a₁ * c₁)) _ ℝ) *ᵥ
      ((kroneckerReindex B (1 : Matrix (Fin (b₁ * c₁)) _ ℝ) *ᵥ
        (vecKronecker x (onesVec d₁ ℝ) ∘ Fin.cast (by rw [← mul_assoc]; exact hqd))) ∘
          Fin.cast h) := by
  rw [kroneckerReindex_mul_one, kroneckerReindex_submatrix_cast_one]
  have hL : kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin a₁) _ ℝ))
      (1 : Matrix (Fin c₁) _ ℝ) =
      reindex (finCongr (Nat.mul_assoc m a₁ c₁).symm)
        (finCongr (Nat.mul_assoc n a₁ c₁).symm)
        (kroneckerReindex A (1 : Matrix (Fin (a₁ * c₁)) _ ℝ)) := by
    rw [← kroneckerReindex_one_assoc A]; ext i j; simp
  have hR : kroneckerReindex (kroneckerReindex B (1 : Matrix (Fin b₁) _ ℝ))
      (1 : Matrix (Fin c₁) _ ℝ) =
      reindex (finCongr (Nat.mul_assoc p b₁ c₁).symm)
        (finCongr (Nat.mul_assoc q b₁ c₁).symm)
        (kroneckerReindex B (1 : Matrix (Fin (b₁ * c₁)) _ ℝ)) := by
    rw [← kroneckerReindex_one_assoc B]; ext i j; simp
  rw [hL, hR]
  generalize kroneckerReindex A (1 : Matrix (Fin (a₁ * c₁)) (Fin (a₁ * c₁)) ℝ) = M
  generalize kroneckerReindex B (1 : Matrix (Fin (b₁ * c₁)) (Fin (b₁ * c₁)) ℝ) = N
  have hn' : n * (a₁ * c₁) = n * a₁ * c₁ := (Nat.mul_assoc n a₁ c₁).symm
  have hq' : q * (b₁ * c₁) = q * b₁ * c₁ := (Nat.mul_assoc q b₁ c₁).symm
  ext i
  simp only [Function.comp_apply, mulVec, dotProduct, reindex_apply, submatrix_apply,
    finCongr_symm, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (finCongr hn').symm _ _ fun k ↦ ?_
  refine Fintype.sum_equiv (finCongr hq').symm _ _ fun r ↦ ?_
  exact congrArg₂ (· * ·) (congrArg₂ M (Fin.ext rfl) (Fin.ext rfl))
    (congrArg₂ (· * ·) (congrArg₂ N (Fin.ext rfl) (Fin.ext rfl))
      (congrArg (vecKronecker x (onesVec d₁ ℝ)) (Fin.ext rfl)))

private lemma mvStp1_mmStp1_rhs {m n p q r e₁ f₁ g₁ h₁ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (x : Fin r → ℝ)
    (hqr : q * e₁ = r * f₁) (hnpe : n * g₁ = p * e₁ * h₁)
    (h : n * g₁ = p * (e₁ * h₁)) :
    kroneckerReindex A (1 : Matrix (Fin g₁) _ ℝ) *ᵥ
      (vecKronecker (kroneckerReindex B (1 : Matrix (Fin e₁) _ ℝ) *ᵥ
        (vecKronecker x (onesVec f₁ ℝ) ∘ Fin.cast hqr)) (onesVec h₁ ℝ) ∘ Fin.cast hnpe) =
    kroneckerReindex A (1 : Matrix (Fin g₁) _ ℝ) *ᵥ
      ((kroneckerReindex B (1 : Matrix (Fin (e₁ * h₁)) _ ℝ) *ᵥ
        (vecKronecker x (onesVec (f₁ * h₁) ℝ) ∘
          Fin.cast (by calc q * (e₁ * h₁) = q * e₁ * h₁ := (mul_assoc _ _ _).symm
            _ = r * f₁ * h₁ := by rw [hqr]
            _ = r * (f₁ * h₁) := mul_assoc _ _ _))) ∘ Fin.cast h) := by
  rw [vecKronecker_mulVec_ones]
  have hR : kroneckerReindex (kroneckerReindex B (1 : Matrix (Fin e₁) _ ℝ))
      (1 : Matrix (Fin h₁) _ ℝ) =
      reindex (finCongr (Nat.mul_assoc p e₁ h₁).symm)
        (finCongr (Nat.mul_assoc q e₁ h₁).symm)
        (kroneckerReindex B (1 : Matrix (Fin (e₁ * h₁)) _ ℝ)) :=
    (reindex_finCongr_eq_iff _ _ _ _).mp (kroneckerReindex_one_assoc B)
  have hv : vecKronecker (vecKronecker x (onesVec f₁ ℝ) ∘ Fin.cast hqr) (onesVec h₁ ℝ) =
      (vecKronecker x (onesVec (f₁ * h₁) ℝ) ∘ Fin.cast (by
        calc q * (e₁ * h₁) = q * e₁ * h₁ := (mul_assoc _ _ _).symm
          _ = r * f₁ * h₁ := by rw [hqr]
          _ = r * (f₁ * h₁) := mul_assoc _ _ _)) ∘ Fin.cast (Nat.mul_assoc q e₁ h₁) := by
    ext j; simp only [Function.comp_apply, vecKronecker_apply, onesVec_apply, mul_one]
    exact congrArg x (Fin.ext (by simp [Fin.divNat, Nat.div_div_eq_div_mul, mul_comm]))
  rw [hR, hv]
  congr 1; ext i
  simp only [Function.comp_apply, mulVec, dotProduct, reindex_apply, submatrix_apply,
    finCongr_symm, finCongr_apply]
  refine (Fintype.sum_equiv (finCongr (Nat.mul_assoc q e₁ h₁).symm) _ _ fun k ↦ ?_).symm
  exact congrArg₂ (· * ·)
    (congrArg₂ (kroneckerReindex B (1 : Matrix (Fin (e₁ * h₁)) _ ℝ)) (Fin.ext rfl) (Fin.ext rfl))
    (congrArg (vecKronecker x (onesVec (f₁ * h₁) ℝ)) (Fin.ext rfl))

private lemma double_kronecker_mulVec_congr {m n p q r u₁ u₂ v₁ v₂ w₁ w₂ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (x : Fin r → ℝ)
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    (h1 : n * u₁ = p * v₁) (h2 : q * v₁ = r * w₁)
    (h3 : n * u₂ = p * v₂) (h4 : q * v₂ = r * w₂) (hrow : m * u₁ = m * u₂) :
    (kroneckerReindex A (1 : Matrix (Fin u₁) _ ℝ) *ᵥ
      ((kroneckerReindex B (1 : Matrix (Fin v₁) _ ℝ) *ᵥ
        (vecKronecker x (onesVec w₁ ℝ) ∘ Fin.cast h2)) ∘ Fin.cast h1)) ∘
        Fin.cast hrow.symm =
    kroneckerReindex A (1 : Matrix (Fin u₂) _ ℝ) *ᵥ
      ((kroneckerReindex B (1 : Matrix (Fin v₂) _ ℝ) *ᵥ
        (vecKronecker x (onesVec w₂ ℝ) ∘ Fin.cast h4)) ∘ Fin.cast h3) := by
  subst hu hv hw; rfl

/-- Compatibility `(A \ltimes B) \vec{\ltimes} x = A \vec{\ltimes} (B \vec{\ltimes} x)`
(`(7.1.701)`). -/
theorem mvStpAction_assoc (A B : CalM) (x : DimFreeVec) :
    mvStpAction (calMMul A B) x = mvStpAction A (mvStpAction B x) := by
  dsimp only [mvStpAction, calMMul]
  have hrow := semiTensor_assoc_row_eq A.1.1.1 A.1.2.1 B.1.1.1 B.1.2.1 x.1.1
  refine dimFreeVec_ext hrow fun i ↦ ?_
  set m := (A.1.1 : ℕ); set n := (A.1.2 : ℕ); set p := (B.1.1 : ℕ)
  set q := (B.1.2 : ℕ); set r := (x.1 : ℕ)
  set a₁ := Nat.lcm n p / n; set b₁ := Nat.lcm n p / p
  set c₁ := Nat.lcm (q * b₁) r / (q * b₁); set d₁ := Nat.lcm (q * b₁) r / r
  set e₁ := Nat.lcm q r / q; set f₁ := Nat.lcm q r / r
  set g₁ := Nat.lcm n (p * e₁) / n; set h₁ := Nat.lcm n (p * e₁) / (p * e₁)
  have hac : a₁ * c₁ = g₁ := Nat.eq_of_mul_eq_mul_left A.1.1.2 (by
    calc m * (a₁ * c₁) = m * a₁ * c₁ := by ring
      _ = m * g₁ := hrow)
  have hbc : b₁ * c₁ = e₁ * h₁ := Nat.eq_of_mul_eq_mul_left B.1.1.2 (by
    calc p * (b₁ * c₁) = (p * b₁) * c₁ := by ring
      _ = (n * a₁) * c₁ := by rw [lcm_mul_div_eq n p]
      _ = n * (a₁ * c₁) := by ring
      _ = n * g₁ := by rw [hac]
      _ = (p * e₁) * h₁ := lcm_mul_div_eq n (p * e₁)
      _ = p * (e₁ * h₁) := by ring)
  have hdf : d₁ = f₁ * h₁ := Nat.eq_of_mul_eq_mul_left x.1.2 (by
    calc r * d₁ = (q * b₁) * c₁ := (lcm_mul_div_eq (q * b₁) r).symm
      _ = q * (b₁ * c₁) := by ring
      _ = q * (e₁ * h₁) := by rw [hbc]
      _ = (q * e₁) * h₁ := by ring
      _ = (r * f₁) * h₁ := by rw [lcm_mul_div_eq q r]
      _ = r * (f₁ * h₁) := by ring)
  change mvStp1 (mmStp1 A.2 B.2) x.2 i = mvStp1 A.2 (mvStp1 B.2 x.2) (Fin.cast hrow i)
  rw [mvStp1_def, mmStp1_def, mvStp1_def, mvStp1_def]
  have h1 : n * (a₁ * c₁) = p * (b₁ * c₁) := by
    calc n * (a₁ * c₁) = (n * a₁) * c₁ := by ring
      _ = (p * b₁) * c₁ := by rw [lcm_mul_div_eq n p]
      _ = p * (b₁ * c₁) := by ring
  have h2 : q * (b₁ * c₁) = r * d₁ := by
    rw [← mul_assoc]; exact lcm_mul_div_eq (q * b₁) r
  have h3 : n * g₁ = p * (e₁ * h₁) := by
    rw [← mul_assoc]; exact lcm_mul_div_eq n (p * e₁)
  have h4 : q * (e₁ * h₁) = r * (f₁ * h₁) := by
    calc q * (e₁ * h₁) = (q * e₁) * h₁ := by ring
      _ = (r * f₁) * h₁ := by rw [lcm_mul_div_eq q r]
      _ = r * (f₁ * h₁) := by ring
  have hac_m : m * (a₁ * c₁) = m * g₁ := congrArg (m * ·) hac
  have hl := congrFun (mvStp1_mmStp1_lhs A.2 B.2 x.2 (lcm_mul_div_eq n p)
    (lcm_mul_div_eq (q * b₁) r) h1) (Fin.cast (Nat.mul_assoc m a₁ c₁) i)
  have hr := congrFun (mvStp1_mmStp1_rhs A.2 B.2 x.2 (lcm_mul_div_eq q r)
    (lcm_mul_div_eq n (p * e₁)) h3) (Fin.cast hrow i)
  have hm := congrFun (double_kronecker_mulVec_congr A.2 B.2 x.2 hac hbc hdf h1 h2 h3 h4
    hac_m) (Fin.cast hrow i)
  dsimp only [Function.comp_apply] at hl hr hm
  have hcast1 : Fin.cast (Nat.mul_assoc m a₁ c₁).symm (Fin.cast (Nat.mul_assoc m a₁ c₁) i) = i :=
    Fin.ext rfl
  have hcast2 : Fin.cast (Nat.mul_assoc m a₁ c₁) i = Fin.cast hac_m.symm (Fin.cast hrow i) :=
    Fin.ext rfl
  rw [hcast1] at hl
  rw [hcast2] at hl
  exact (hl.trans hm).trans hr.symm

private lemma mvStp1_one_left {p : ℕ} (hp : 0 < p) (v : Fin p → ℝ) :
    mvStp1 (1 : Matrix (Fin 1) (Fin 1) ℝ) v =
      fun j ↦ v (Fin.cast (by rw [Nat.lcm_one_left, Nat.div_one, one_mul]) j) := by
  have hmat : kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin (Nat.lcm 1 p / 1)) _ ℝ) = 1 := kroneckerReindex_one_one
  ext j
  rw [mvStp1_def, hmat, Matrix.one_mulVec]
  simp only [Function.comp_apply, vecKronecker_apply, onesVec_apply, mul_one]
  exact congrArg v (Fin.ext (by simp [Fin.divNat, Nat.div_self hp]))

/-- Identity action `CalM.one \vec{\ltimes} x = x` (`(7.1.702)`). -/
theorem one_mvStpAction (x : DimFreeVec) : mvStpAction CalM.one x = x := by
  have hr : (mvStpAction CalM.one x).1.1 = x.1.1 := by
    rw [mvStpAction_fst, CalM.one_def]
    change 1 * (Nat.lcm 1 (x.1 : ℕ) / 1) = (x.1 : ℕ)
    simp
  refine dimFreeVec_ext hr fun i ↦ ?_
  dsimp only [mvStpAction, CalM.one]
  exact (congrFun (mvStp1_one_left x.1.2 x.2) _).trans (congrArg x.2 (Fin.ext rfl))

instance : MulAction CalM DimFreeVec where
  smul := mvStpAction
  one_smul := one_mvStpAction
  mul_smul A B x := mvStpAction_assoc A B x

private lemma kronecker_mvStp1_congr {m n p u₁ u₂ v₁ v₂ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin p → ℝ)
    (hu : u₁ = u₂) (hv : v₁ = v₂) (h1 : n * u₁ = p * v₁) (h2 : n * u₂ = p * v₂)
    (hrow : m * u₁ = m * u₂) :
    (kroneckerReindex A (1 : Matrix (Fin u₁) _ ℝ) *ᵥ
      (vecKronecker x (onesVec v₁ ℝ) ∘ Fin.cast h1)) ∘ Fin.cast hrow.symm =
    kroneckerReindex A (1 : Matrix (Fin u₂) _ ℝ) *ᵥ
      (vecKronecker x (onesVec v₂ ℝ) ∘ Fin.cast h2) := by
  subst hu hv; rfl

private lemma mvStp1_kronecker_ones_aux {m n p k : ℕ} (hn : 0 < n) (hp : 0 < p)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin p → ℝ) (c : ℕ)
    (htc : Nat.lcm n p * c = Nat.lcm n (p * k))
    (hdim : m * (Nat.lcm n p / n) * c = m * (Nat.lcm n (p * k) / n))
    (i : Fin (m * (Nat.lcm n p / n) * c)) :
    mvStp1 A (vecKronecker x (onesVec k ℝ)) (Fin.cast hdim i) =
      vecKronecker (mvStp1 A x) (onesVec c ℝ) i := by
  let t := Nat.lcm n p; let t' := Nat.lcm n (p * k)
  have ha' : t' / n = (t / n) * c := Nat.eq_of_mul_eq_mul_left hn (by
    calc n * (t' / n) = t' := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
      _ = t * c := htc.symm
      _ = (n * (t / n)) * c := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)]
      _ = n * ((t / n) * c) := by ring)
  have hb' : k * (t' / (p * k)) = (t / p) * c := Nat.eq_of_mul_eq_mul_left hp (by
    calc p * (k * (t' / (p * k))) = (p * k) * (t' / (p * k)) := by ring
      _ = t' := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
      _ = t * c := htc.symm
      _ = (p * (t / p)) * c := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)]
      _ = p * ((t / p) * c) := by ring)
  rw [mvStp1_def, mvStp1_def, vecKronecker_mulVec_ones]
  have hL : kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin (t / n)) _ ℝ))
      (1 : Matrix (Fin c) _ ℝ) =
      reindex (finCongr (Nat.mul_assoc m (t / n) c).symm)
        (finCongr (Nat.mul_assoc n (t / n) c).symm)
        (kroneckerReindex A (1 : Matrix (Fin ((t / n) * c)) _ ℝ)) :=
    (reindex_finCongr_eq_iff _ _ _ _).mp (kroneckerReindex_one_assoc A)
  have h1 : n * (t' / n) = p * (k * (t' / (p * k))) := by
    calc n * (t' / n) = t' := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
      _ = (p * k) * (t' / (p * k)) := (Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)).symm
      _ = p * (k * (t' / (p * k))) := by ring
  have h2 : n * ((t / n) * c) = p * ((t / p) * c) := by
    calc n * ((t / n) * c) = (n * (t / n)) * c := by ring
      _ = (p * (t / p)) * c := by rw [lcm_mul_div_eq n p]
      _ = p * ((t / p) * c) := by ring
  have hvec1 : vecKronecker (vecKronecker x (onesVec k ℝ)) (onesVec (t' / (p * k)) ℝ) ∘
      Fin.cast (lcm_mul_div_eq n (p * k)) =
      vecKronecker x (onesVec (k * (t' / (p * k))) ℝ) ∘ Fin.cast h1 := by
    ext j; simp only [Function.comp_apply, vecKronecker_apply, onesVec_apply, mul_one]
    exact congrArg x (Fin.ext (by simp [Fin.divNat, Nat.div_div_eq_div_mul, mul_comm]))
  have hvec2 : vecKronecker (vecKronecker x (onesVec (t / p) ℝ) ∘ Fin.cast (lcm_mul_div_eq n p))
      (onesVec c ℝ) =
      (vecKronecker x (onesVec ((t / p) * c) ℝ) ∘ Fin.cast h2) ∘
        Fin.cast (Nat.mul_assoc n (t / n) c) := by
    ext j; simp only [Function.comp_apply, vecKronecker_apply, onesVec_apply, mul_one]
    exact congrArg x (Fin.ext (by simp [Fin.divNat, Nat.div_div_eq_div_mul, mul_comm]))
  rw [hvec1, hL, hvec2]
  have hrow_k : m * (t' / n) = m * ((t / n) * c) := congrArg (m * ·) ha'
  have hc_eq := congrFun (kronecker_mvStp1_congr A x ha' hb' h1 h2 hrow_k)
    (Fin.cast (Nat.mul_assoc m (t / n) c) i)
  dsimp only [Function.comp_apply] at hc_eq
  calc _ = (kroneckerReindex A (1 : Matrix (Fin (t' / n)) _ ℝ) *ᵥ
          (vecKronecker x (onesVec (k * (t' / (p * k))) ℝ) ∘ Fin.cast h1))
          (Fin.cast hrow_k.symm (Fin.cast (Nat.mul_assoc m (t / n) c) i)) :=
        congrArg _ (Fin.ext rfl)
    _ = (kroneckerReindex A (1 : Matrix (Fin ((t / n) * c)) _ ℝ) *ᵥ
          (vecKronecker x (onesVec ((t / p) * c) ℝ) ∘ Fin.cast h2))
          (Fin.cast (Nat.mul_assoc m (t / n) c) i) := hc_eq
    _ = _ := by
        simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, finCongr_symm,
          finCongr_apply, Function.comp_apply]
        refine Fintype.sum_equiv (finCongr (Nat.mul_assoc n (t / n) c).symm) _ _ fun r ↦ ?_
        exact congrArg₂ (· * ·)
          (congrArg₂ (kroneckerReindex A (1 : Matrix (Fin ((t / n) * c)) _ ℝ))
            (Fin.ext rfl) (Fin.ext rfl))
          (congrArg (vecKronecker x (onesVec ((t / p) * c) ℝ)) (Fin.ext rfl))

private lemma mvStpAction_kronecker_ones (A : CalM) (x : DimFreeVec) (k : ℕ+) :
    dimFreeEquiv
      (mvStpAction A ⟨⟨x.1.1 * k.1, Nat.mul_pos x.1.2 k.2⟩, vecKronecker x.2 (onesVec k.1 ℝ)⟩)
      (mvStpAction A x) := by
  let t := Nat.lcm (A.1.2 : ℕ) (x.1 : ℕ)
  let t' := Nat.lcm (A.1.2 : ℕ) ((x.1 : ℕ) * (k : ℕ))
  have hdiv : t ∣ t' := Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
    ((dvd_mul_right _ _).trans (Nat.dvd_lcm_right _ _))
  let c : ℕ+ := ⟨t' / t, Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.1.2.2
    (Nat.mul_pos x.1.2 k.2)) hdiv) (Nat.lcm_pos A.1.2.2 x.1.2)⟩
  have htc : t * (c : ℕ) = t' := Nat.mul_div_cancel' hdiv
  have ha' : t' / (A.1.2 : ℕ) = (t / (A.1.2 : ℕ)) * (c : ℕ) :=
    Nat.eq_of_mul_eq_mul_left A.1.2.2 (by
      calc (A.1.2 : ℕ) * (t' / (A.1.2 : ℕ)) = t' := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
        _ = t * (c : ℕ) := htc.symm
        _ = (A.1.2 : ℕ) * ((t / (A.1.2 : ℕ)) * (c : ℕ)) := by
          rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)])
  have hdim : (A.1.1 : ℕ) * (t / (A.1.2 : ℕ)) * (c : ℕ) = (A.1.1 : ℕ) * (t' / (A.1.2 : ℕ)) := by
    rw [mul_assoc, ← ha']
  let y := mvStpAction A x
  have heq : (⟨⟨y.1.1 * c.1, Nat.mul_pos y.1.2 c.2⟩, vecKronecker y.2 (onesVec c.1 ℝ)⟩ :
      DimFreeVec) =
      mvStpAction A ⟨⟨x.1.1 * k.1, Nat.mul_pos x.1.2 k.2⟩, vecKronecker x.2 (onesVec k.1 ℝ)⟩ :=
    dimFreeVec_ext hdim fun i ↦
      (mvStp1_kronecker_ones_aux A.1.2.2 x.1.2 A.2 x.2 c.1 htc hdim i).symm
  exact Eq.mp (congrArg (fun z ↦ dimFreeEquiv z (mvStpAction A x)) heq)
    (dimFreeEquiv_vecKronecker_ones y c)

private lemma mvStp1_kronecker_one_aux {m n p k : ℕ} (hn : 0 < n) (hp : 0 < p)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin p → ℝ) (c : ℕ)
    (htc : Nat.lcm n p * c = Nat.lcm (n * k) p)
    (hdim : m * (Nat.lcm n p / n) * c = m * k * (Nat.lcm (n * k) p / (n * k)))
    (i : Fin (m * (Nat.lcm n p / n) * c)) :
    mvStp1 (kroneckerReindex A (1 : Matrix (Fin k) (Fin k) ℝ)) x (Fin.cast hdim i) =
      vecKronecker (mvStp1 A x) (onesVec c ℝ) i := by
  let t := Nat.lcm n p; let t' := Nat.lcm (n * k) p
  have ha' : k * (t' / (n * k)) = (t / n) * c := Nat.eq_of_mul_eq_mul_left hn (by
    calc n * (k * (t' / (n * k))) = (n * k) * (t' / (n * k)) := by ring
      _ = t' := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
      _ = t * c := htc.symm
      _ = (n * (t / n)) * c := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)]
      _ = n * ((t / n) * c) := by ring)
  have hb' : t' / p = (t / p) * c := Nat.eq_of_mul_eq_mul_left hp (by
    calc p * (t' / p) = t' := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
      _ = t * c := htc.symm
      _ = (p * (t / p)) * c := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)]
      _ = p * ((t / p) * c) := by ring)
  rw [mvStp1_def, mvStp1_def, vecKronecker_mulVec_ones]
  have hL1 : kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin k) _ ℝ))
      (1 : Matrix (Fin (t' / (n * k))) _ ℝ) =
      reindex (finCongr (Nat.mul_assoc m k (t' / (n * k))).symm)
        (finCongr (Nat.mul_assoc n k (t' / (n * k))).symm)
        (kroneckerReindex A (1 : Matrix (Fin (k * (t' / (n * k)))) _ ℝ)) :=
    (reindex_finCongr_eq_iff _ _ _ _).mp (kroneckerReindex_one_assoc A)
  have hL2 : kroneckerReindex (kroneckerReindex A (1 : Matrix (Fin (t / n)) _ ℝ))
      (1 : Matrix (Fin c) _ ℝ) =
      reindex (finCongr (Nat.mul_assoc m (t / n) c).symm)
        (finCongr (Nat.mul_assoc n (t / n) c).symm)
        (kroneckerReindex A (1 : Matrix (Fin ((t / n) * c)) _ ℝ)) :=
    (reindex_finCongr_eq_iff _ _ _ _).mp (kroneckerReindex_one_assoc A)
  have h1 : n * (k * (t' / (n * k))) = p * (t' / p) := by
    rw [← mul_assoc]; exact lcm_mul_div_eq (n * k) p
  have h2 : n * ((t / n) * c) = p * ((t / p) * c) := by
    calc n * ((t / n) * c) = (n * (t / n)) * c := by ring
      _ = (p * (t / p)) * c := by rw [lcm_mul_div_eq n p]
      _ = p * ((t / p) * c) := by ring
  have hvec2 : vecKronecker (vecKronecker x (onesVec (t / p) ℝ) ∘ Fin.cast (lcm_mul_div_eq n p))
      (onesVec c ℝ) =
      (vecKronecker x (onesVec ((t / p) * c) ℝ) ∘ Fin.cast h2) ∘
        Fin.cast (Nat.mul_assoc n (t / n) c) := by
    ext j; simp only [Function.comp_apply, vecKronecker_apply, onesVec_apply, mul_one]
    exact congrArg x (Fin.ext (by simp [Fin.divNat, Nat.div_div_eq_div_mul, mul_comm]))
  have hrow_k : m * (k * (t' / (n * k))) = m * ((t / n) * c) := congrArg (m * ·) ha'
  have hc_eq := congrFun (kronecker_mvStp1_congr A x ha' hb' h1 h2 hrow_k)
    (Fin.cast (Nat.mul_assoc m (t / n) c) i)
  dsimp only [Function.comp_apply] at hc_eq
  rw [hL1, hL2, hvec2]
  calc _ = (kroneckerReindex A (1 : Matrix (Fin (k * (t' / (n * k)))) _ ℝ) *ᵥ
          (vecKronecker x (onesVec (t' / p) ℝ) ∘ Fin.cast h1))
          (Fin.cast hrow_k.symm (Fin.cast (Nat.mul_assoc m (t / n) c) i)) := by
        simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, finCongr_symm,
          finCongr_apply, Function.comp_apply]
        refine Fintype.sum_equiv (finCongr (Nat.mul_assoc n k (t' / (n * k)))) _ _ fun r ↦ ?_
        exact congrArg₂ (· * ·)
          (congrArg₂ (kroneckerReindex A (1 : Matrix (Fin (k * (t' / (n * k)))) _ ℝ))
            (Fin.ext rfl) (Fin.ext rfl))
          (congrArg (vecKronecker x (onesVec (t' / p) ℝ)) (Fin.ext rfl))
    _ = (kroneckerReindex A (1 : Matrix (Fin ((t / n) * c)) _ ℝ) *ᵥ
          (vecKronecker x (onesVec ((t / p) * c) ℝ) ∘ Fin.cast h2))
          (Fin.cast (Nat.mul_assoc m (t / n) c) i) := hc_eq
    _ = _ := by
        simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, finCongr_symm,
          finCongr_apply, Function.comp_apply]
        refine Fintype.sum_equiv (finCongr (Nat.mul_assoc n (t / n) c).symm) _ _ fun r ↦ ?_
        exact congrArg₂ (· * ·)
          (congrArg₂ (kroneckerReindex A (1 : Matrix (Fin ((t / n) * c)) _ ℝ))
            (Fin.ext rfl) (Fin.ext rfl))
          (congrArg (vecKronecker x (onesVec ((t / p) * c) ℝ)) (Fin.ext rfl))

private lemma mvStpAction_kronecker_one (A : CalM) (k : ℕ+) (x : DimFreeVec) :
    dimFreeEquiv
      (mvStpAction ⟨(⟨A.1.1.1 * k.1, Nat.mul_pos A.1.1.2 k.2⟩,
        ⟨A.1.2.1 * k.1, Nat.mul_pos A.1.2.2 k.2⟩),
        kroneckerReindex A.2 (1 : Matrix (Fin k.1) (Fin k.1) ℝ)⟩ x)
      (mvStpAction A x) := by
  let t := Nat.lcm (A.1.2 : ℕ) (x.1 : ℕ)
  let t' := Nat.lcm ((A.1.2 : ℕ) * (k : ℕ)) (x.1 : ℕ)
  have hdiv : t ∣ t' := Nat.lcm_dvd
    ((dvd_mul_right _ _).trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)
  let c : ℕ+ := ⟨t' / t, Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos
    (Nat.mul_pos A.1.2.2 k.2) x.1.2) hdiv) (Nat.lcm_pos A.1.2.2 x.1.2)⟩
  have htc : t * (c : ℕ) = t' := Nat.mul_div_cancel' hdiv
  have ha' : (k : ℕ) * (t' / ((A.1.2 : ℕ) * (k : ℕ))) = (t / (A.1.2 : ℕ)) * (c : ℕ) :=
    Nat.eq_of_mul_eq_mul_left A.1.2.2 (by
      calc (A.1.2 : ℕ) * ((k : ℕ) * (t' / ((A.1.2 : ℕ) * (k : ℕ))))
          = ((A.1.2 : ℕ) * (k : ℕ)) * (t' / ((A.1.2 : ℕ) * (k : ℕ))) := by ring
        _ = t' := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
        _ = t * (c : ℕ) := htc.symm
        _ = (A.1.2 : ℕ) * ((t / (A.1.2 : ℕ)) * (c : ℕ)) := by
          rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)])
  have hdim : (A.1.1 : ℕ) * (t / (A.1.2 : ℕ)) * (c : ℕ) =
      (A.1.1 : ℕ) * (k : ℕ) * (t' / ((A.1.2 : ℕ) * (k : ℕ))) := by
    rw [mul_assoc, ← ha', mul_assoc]
  let y := mvStpAction A x
  have heq : (⟨⟨y.1.1 * c.1, Nat.mul_pos y.1.2 c.2⟩, vecKronecker y.2 (onesVec c.1 ℝ)⟩ :
      DimFreeVec) =
      mvStpAction ⟨(⟨A.1.1.1 * k.1, Nat.mul_pos A.1.1.2 k.2⟩,
        ⟨A.1.2.1 * k.1, Nat.mul_pos A.1.2.2 k.2⟩),
        kroneckerReindex A.2 (1 : Matrix (Fin k.1) (Fin k.1) ℝ)⟩ x :=
    dimFreeVec_ext hdim fun i ↦
      (mvStp1_kronecker_one_aux A.1.2.2 x.1.2 A.2 x.2 c.1 htc hdim i).symm
  exact Eq.mp (congrArg (fun z ↦ dimFreeEquiv z (mvStpAction A x)) heq)
    (dimFreeEquiv_vecKronecker_ones y c)

/-- Norm bound `\|A \vec{\ltimes} x\|_{\cal V} \le \sqrt{\frac{n}{m}} \|A\|_F \|x\|_{\cal V}`
for `mvStpAction`. -/
theorem mvStpAction_vvNorm_le (A : CalM) (x : DimFreeVec) :
    vvNorm (mvStpAction A x) ≤
      Real.sqrt ((A.1.2.1 : ℝ) / (A.1.1.1 : ℝ) *
        ∑ i : Fin A.1.1, ∑ j : Fin A.1.2, A.2 i j ^ 2) * vvNorm x := by
  set m := (A.1.1 : ℕ); set n := (A.1.2 : ℕ); set p := (x.1 : ℕ)
  set t := Nat.lcm n p; set a := t / n; set b := t / p
  have ha_pos : 0 < a := lcm_div_left_pos' A.1.2.2 x.1.2
  have hb_pos : 0 < b := lcm_div_right_pos' A.1.2.2 x.1.2
  have hna : n * a = t := Nat.mul_div_cancel' (Nat.dvd_lcm_left n p)
  have hpb : p * b = t := Nat.mul_div_cancel' (Nat.dvd_lcm_right n p)
  set u : Fin (n * a) → ℝ :=
    vecKronecker x.2 (onesVec b ℝ) ∘ Fin.cast (lcm_mul_div_eq n p)
  have hdot_x : ((t : ℝ)⁻¹ * (u ⬝ᵥ u)) = vvInner x x := by
    rw [vvInner_eq_embedVec x x (Nat.lcm_pos A.1.2.2 x.1.2)
      (Nat.dvd_lcm_right n p) (Nat.dvd_lcm_right n p)]
    congr 1; rw [dotProduct, dotProduct]
    refine Fintype.sum_equiv (finCongr hna) _ _ fun idx ↦ ?_
    have hc := vecKronecker_ones_eq_embedVec x hpb (Nat.dvd_lcm_right n p) (finCongr hna idx)
    have hidx : Fin.cast (lcm_mul_div_eq n p) idx =
        Fin.cast hpb.symm (finCongr hna idx) := by ext; rfl
    dsimp only [u, Function.comp_apply]; rw [hidx, hc]; rfl
  have hrow : ∀ (i₀ : Fin A.1.1) (α : Fin a),
      mvStp1 A.2 x.2 (finProdFinEquiv (i₀, α)) =
        ∑ j : Fin A.1.2, A.2 i₀ j * u (finProdFinEquiv (j, α)) := by
    intro i₀ α; rw [mvStp1_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · have hi₀ : (finProdFinEquiv (i₀, α)).divNat = i₀ := by
        ext; simp [Fin.divNat, finProdFinEquiv, add_comm,
          Nat.add_mul_div_left _ _ ha_pos, Nat.div_eq_of_lt α.isLt]
      have hj₀ : (finProdFinEquiv (j, α)).divNat = j := by
        ext; simp [Fin.divNat, finProdFinEquiv, add_comm,
          Nat.add_mul_div_left _ _ ha_pos, Nat.div_eq_of_lt α.isLt]
      have hα₁ : (finProdFinEquiv (i₀, α)).modNat = α := by
        ext; simp [Fin.modNat, finProdFinEquiv, Nat.mod_eq_of_lt α.isLt]
      have hα₂ : (finProdFinEquiv (j, α)).modNat = α := by
        ext; simp [Fin.modNat, finProdFinEquiv, Nat.mod_eq_of_lt α.isLt]
      simp only [kroneckerReindex_apply, Matrix.one_apply, hi₀, hj₀, hα₁, hα₂,
        ↓reduceIte, mul_one, u, Function.comp_apply, b, t, n, p]
    · intro β _ hβ
      have hα₁ : (finProdFinEquiv (i₀, α)).modNat = α := by
        ext; simp [Fin.modNat, finProdFinEquiv, Nat.mod_eq_of_lt α.isLt]
      have hβ₁ : (finProdFinEquiv (j, β)).modNat = β := by
        ext; simp [Fin.modNat, finProdFinEquiv, Nat.mod_eq_of_lt β.isLt]
      simp [kroneckerReindex_apply, hα₁, hβ₁, hβ.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum_y : (∑ i : Fin (m * a), mvStp1 A.2 x.2 i ^ 2) ≤
      (∑ i₀ : Fin A.1.1, ∑ j : Fin A.1.2, A.2 i₀ j ^ 2) * (u ⬝ᵥ u) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hu_sum : u ⬝ᵥ u = ∑ α : Fin a, ∑ j : Fin n, u (finProdFinEquiv (j, α)) ^ 2 := by
      rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [sq]
    rw [hu_sum, Finset.mul_sum]
    calc ∑ i₀ : Fin m, ∑ α : Fin a, mvStp1 A.2 x.2 (finProdFinEquiv (i₀, α)) ^ 2
        ≤ ∑ i₀ : Fin m, ∑ α : Fin a,
            (∑ j : Fin n, A.2 i₀ j ^ 2) * (∑ j : Fin n, u (finProdFinEquiv (j, α)) ^ 2) := by
          refine Finset.sum_le_sum fun i₀ _ ↦ Finset.sum_le_sum fun α _ ↦ ?_
          rw [hrow i₀ α]
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A.2 i₀)
            (fun j ↦ u (finProdFinEquiv (j, α)))
      _ = ∑ α : Fin a, (∑ i₀ : Fin m, ∑ j : Fin n, A.2 i₀ j ^ 2) *
            ∑ j : Fin n, u (finProdFinEquiv (j, α)) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ by rw [← Finset.sum_mul]
  have hinner_le : vvInner (mvStpAction A x) (mvStpAction A x) ≤
      ((n : ℝ) / (m : ℝ) * ∑ i : Fin m, ∑ j : Fin n, A.2 i j ^ 2) * vvInner x x := by
    rw [mvStpAction_def, vvInner_self_eq, dotProduct]; dsimp only; simp_rw [← sq]
    calc ((m * a : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m * a), mvStp1 A.2 x.2 i ^ 2
        ≤ ((m * a : ℕ) : ℝ)⁻¹ * ((∑ i₀ : Fin m, ∑ j : Fin n, A.2 i₀ j ^ 2) * (u ⬝ᵥ u)) := by
          gcongr
      _ = ((n : ℝ) / (m : ℝ) * ∑ i₀ : Fin m, ∑ j : Fin n, A.2 i₀ j ^ 2) *
            ((t : ℝ)⁻¹ * (u ⬝ᵥ u)) := by
          have hna_r : (t : ℝ) = (n : ℝ) * (a : ℝ) := by exact_mod_cast hna.symm
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.1.1.2.ne'
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.1.2.2.ne'
          have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
          rw [Nat.cast_mul, hna_r]; field_simp [hm_ne, hn_ne, ha_ne]
      _ = _ := by rw [hdot_x]
  have hnonneg : 0 ≤ (A.1.2.1 : ℝ) / (A.1.1.1 : ℝ) *
      ∑ i : Fin A.1.1, ∑ j : Fin A.1.2, A.2 i j ^ 2 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [vvNorm_def, vvNorm_def, ← Real.sqrt_mul hnonneg]
  exact Real.sqrt_le_sqrt hinner_le

private lemma mvStpAction_congr_vec (A : CalM) {x y : DimFreeVec} (hxy : dimFreeEquiv x y) :
    dimFreeEquiv (mvStpAction A x) (mvStpAction A y) := by
  let T := Nat.lcm (x.1 : ℕ) (y.1 : ℕ)
  let kx : ℕ+ := ⟨T / x.1.1, lcm_div_left_pos' x.1.2 y.1.2⟩
  let ky : ℕ+ := ⟨T / y.1.1, lcm_div_right_pos' x.1.2 y.1.2⟩
  let x' : DimFreeVec := ⟨⟨x.1.1 * kx.1, Nat.mul_pos x.1.2 kx.2⟩, vecKronecker x.2 (onesVec kx.1 ℝ)⟩
  let y' : DimFreeVec := ⟨⟨y.1.1 * ky.1, Nat.mul_pos y.1.2 ky.2⟩, vecKronecker y.2 (onesVec ky.1 ℝ)⟩
  have hx' : (x'.1 : ℕ) = Nat.lcm (x.1 : ℕ) (y.1 : ℕ) := pnat_lcm_mul_div_left x.1 y.1
  have hy' : (y'.1 : ℕ) = Nat.lcm (x.1 : ℕ) (y.1 : ℕ) := pnat_lcm_mul_div_right x.1 y.1
  have hvec_eq : x' = y' := by
    refine dimFreeVec_ext (hx'.trans hy'.symm) fun i ↦ ?_
    rw [dimFreeEquiv_def] at hxy
    have hz : ∀ j, (vecSub x y).2 j = 0 := fun j ↦ congrFun hxy j
    have h0 := (hz _).symm.trans (vecSub_apply x y (Fin.cast hx' i))
    have hsub := sub_eq_zero.mp h0.symm
    have hx_eq : vecKronecker x.2 (onesVec (Nat.lcm (x.1 : ℕ) (y.1 : ℕ) / x.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left (x.1 : ℕ) (y.1 : ℕ))).symm
          (Fin.cast hx' i)) = x'.2 i := by
      have hr : x'.2 i = vecKronecker x.2 (onesVec kx.1 ℝ)
          (Fin.cast (rfl : (x'.1 : ℕ) = (x.1 : ℕ) * (kx : ℕ)) i) := rfl
      rw [hr, vecKronecker_apply, vecKronecker_apply, onesVec_apply, onesVec_apply, mul_one,
        mul_one]
      exact congrArg x.2 (Fin.ext rfl)
    have hy_eq : vecKronecker y.2 (onesVec (Nat.lcm (x.1 : ℕ) (y.1 : ℕ) / y.1) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right (x.1 : ℕ) (y.1 : ℕ))).symm
          (Fin.cast hx' i)) = y'.2 (Fin.cast (hx'.trans hy'.symm) i) := by
      have hr : y'.2 (Fin.cast (hx'.trans hy'.symm) i) =
          vecKronecker y.2 (onesVec ky.1 ℝ)
            (Fin.cast (rfl : (y'.1 : ℕ) = (y.1 : ℕ) * (ky : ℕ))
              (Fin.cast (hx'.trans hy'.symm) i)) := rfl
      rw [hr, vecKronecker_apply, vecKronecker_apply, onesVec_apply, onesVec_apply, mul_one,
        mul_one]
      exact congrArg y.2 (Fin.ext rfl)
    exact hx_eq.symm.trans (hsub.trans hy_eq)
  have h1 := mvStpAction_kronecker_ones A x kx
  have h2 := mvStpAction_kronecker_ones A y ky
  change dimFreeEquiv (mvStpAction A x') (mvStpAction A x) at h1
  change dimFreeEquiv (mvStpAction A y') (mvStpAction A y) at h2
  rw [hvec_eq] at h1
  exact dimFreeEquiv_trans (dimFreeEquiv_symm h1) h2

private lemma dimFreeEquiv_vecAdd_of_same_dim (a b : DimFreeVec) (hab : a.1 = b.1) :
    dimFreeEquiv ⟨a.1, fun i ↦ a.2 i + b.2 (Fin.cast (congrArg PNat.val hab) i)⟩
      (vecAdd a b) := by
  rcases a with ⟨d, u⟩; rcases b with ⟨d', v⟩; dsimp only at hab; subst hab
  have hdim : ((vecAdd ⟨d, u⟩ ⟨d, v⟩).1 : ℕ) = (d : ℕ) := by
    rw [vecAdd_fst]; exact Nat.lcm_self d
  have heq : (⟨d, fun i ↦ u i + v (Fin.cast (congrArg PNat.val (rfl : d = d)) i)⟩ :
      DimFreeVec) = vecAdd ⟨d, u⟩ ⟨d, v⟩ := by
    refine dimFreeVec_ext hdim.symm fun i ↦ ?_
    have hva := vecAdd_apply ⟨d, u⟩ ⟨d, v⟩ (Fin.cast (Nat.lcm_self d).symm i)
    have hcast : (vecAdd ⟨d, u⟩ ⟨d, v⟩).2 (Fin.cast hdim.symm i) =
        (vecAdd ⟨d, u⟩ ⟨d, v⟩).2
          (Fin.cast (congrArg (fun x : ℕ+ ↦ (x : ℕ)) (vecAdd_fst ⟨d, u⟩ ⟨d, v⟩)).symm
            (Fin.cast (Nat.lcm_self d).symm i)) := congrArg _ (Fin.ext rfl)
    refine Eq.trans ?_ (hcast.trans hva).symm
    simp only [vecKronecker_apply, onesVec_apply, mul_one]
    refine congrArg₂ (· + ·) (congrArg u (Fin.ext ?_)) (congrArg v (Fin.ext ?_)) <;>
      simp [Fin.divNat]
  rw [heq]; exact dimFreeEquiv_refl _

private lemma mvStpAction_vecAdd (A : CalM) (x y : DimFreeVec) :
    dimFreeEquiv (mvStpAction A (vecAdd x y)) (vecAdd (mvStpAction A x) (mvStpAction A y)) := by
  let T := Nat.lcm (x.1 : ℕ) (y.1 : ℕ); have hT : 0 < T := Nat.lcm_pos x.1.2 y.1.2
  let Tp : ℕ+ := ⟨T, hT⟩
  let kx : ℕ+ := ⟨T / x.1.1, lcm_div_left_pos' x.1.2 y.1.2⟩
  let ky : ℕ+ := ⟨T / y.1.1, lcm_div_right_pos' x.1.2 y.1.2⟩
  have hkx : (x.1 : ℕ) * kx.1 = T := pnat_lcm_mul_div_left x.1 y.1
  have hky : (y.1 : ℕ) * ky.1 = T := pnat_lcm_mul_div_right x.1 y.1
  set u : Fin Tp → ℝ := vecKronecker x.2 (onesVec kx.1 ℝ) ∘ Fin.cast hkx.symm
  set v : Fin Tp → ℝ := vecKronecker y.2 (onesVec ky.1 ℝ) ∘ Fin.cast hky.symm
  have huv : vecAdd x y = ⟨Tp, u + v⟩ := by
    rw [vecAdd_def]; refine dimFreeVec_ext rfl fun i ↦ ?_; rfl
  have heq_mv : mvStp1 A.2 (u + v) = fun i ↦ mvStp1 A.2 u i + mvStp1 A.2 v i := by
    ext i
    simp only [mvStp1_apply, vecKronecker_add_left, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  have hlin : mvStpAction A ⟨Tp, u + v⟩ =
      ⟨(mvStpAction A ⟨Tp, u⟩).1,
        fun i ↦ (mvStpAction A ⟨Tp, u⟩).2 i + (mvStpAction A ⟨Tp, v⟩).2 i⟩ :=
    dimFreeVec_ext rfl fun i ↦ congrFun heq_mv i
  have hsame : dimFreeEquiv
      ⟨(mvStpAction A ⟨Tp, u⟩).1,
        fun i ↦ (mvStpAction A ⟨Tp, u⟩).2 i + (mvStpAction A ⟨Tp, v⟩).2 i⟩
      (vecAdd (mvStpAction A ⟨Tp, u⟩) (mvStpAction A ⟨Tp, v⟩)) :=
    dimFreeEquiv_vecAdd_of_same_dim (mvStpAction A ⟨Tp, u⟩) (mvStpAction A ⟨Tp, v⟩) rfl
  have hx' : (⟨Tp, u⟩ : DimFreeVec) =
      ⟨⟨x.1.1 * kx.1, Nat.mul_pos x.1.2 kx.2⟩, vecKronecker x.2 (onesVec kx.1 ℝ)⟩ :=
    dimFreeVec_ext hkx.symm fun i ↦ by dsimp only [u, Function.comp_apply]; rfl
  have hy' : (⟨Tp, v⟩ : DimFreeVec) =
      ⟨⟨y.1.1 * ky.1, Nat.mul_pos y.1.2 ky.2⟩, vecKronecker y.2 (onesVec ky.1 ℝ)⟩ :=
    dimFreeVec_ext hky.symm fun i ↦ by dsimp only [v, Function.comp_apply]; rfl
  have hx1 := mvStpAction_kronecker_ones A x kx
  have hy1 := mvStpAction_kronecker_ones A y ky
  rw [← hx'] at hx1; rw [← hy'] at hy1
  rw [huv, hlin]
  exact dimFreeEquiv_trans hsame (vecAdd_congr hx1 hy1)

private lemma mvStpAction_vecSmul (A : CalM) (c : ℝ) (x : DimFreeVec) :
    mvStpAction A (vecSmul c x) = vecSmul c (mvStpAction A x) := by
  have heq : mvStp1 A.2 (c • x.2) = c • mvStp1 A.2 x.2 := by
    ext i
    simp only [mvStp1_apply, vecKronecker_smul_left, Pi.smul_apply,
      smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
  rw [vecSmul_def, vecSmul_def]
  exact dimFreeVec_ext rfl fun i ↦ congrFun heq i

/-- Continuity bound `vvDist (mvStpAction A x) (mvStpAction A y) ≤ C * vvDist x y`. -/
theorem mvStpAction_vvDist_le (A : CalM) (x y : DimFreeVec) :
    vvDist (mvStpAction A x) (mvStpAction A y) ≤
      Real.sqrt ((A.1.2.1 : ℝ) / (A.1.1.1 : ℝ) *
        ∑ i : Fin A.1.1, ∑ j : Fin A.1.2, A.2 i j ^ 2) * vvDist x y := by
  have hsub_add : ∀ u z : DimFreeVec, vecSub u z = vecAdd u (vecSmul (-1) z) := fun u z ↦ by
    rw [vecSub_def, vecAdd_def, vecSmul_def]
    refine dimFreeVec_ext rfl fun i ↦ ?_
    dsimp only
    simp only [vecKronecker_apply, onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul, neg_one_mul,
      ← sub_eq_add_neg]
    congr 1
  have hsub : dimFreeEquiv (vecSub (mvStpAction A x) (mvStpAction A y))
      (mvStpAction A (vecSub x y)) := by
    have heq : vecSub (mvStpAction A x) (mvStpAction A y) =
        vecAdd (mvStpAction A x) (mvStpAction A (vecSmul (-1) y)) := by
      rw [hsub_add, mvStpAction_vecSmul]
    have hadd := dimFreeEquiv_symm (mvStpAction_vecAdd A x (vecSmul (-1) y))
    rw [← hsub_add] at hadd; rw [← heq] at hadd; exact hadd
  have hnorm : vvDist (mvStpAction A x) (mvStpAction A y) =
      vvNorm (mvStpAction A (vecSub x y)) := by
    rw [vvDist_def, vvNorm_def, vvNorm_def, vvInner_congr hsub hsub]
  rw [hnorm, vvDist_def]
  exact mvStpAction_vvNorm_le A (vecSub x y)

/-- Continuous linear map induced on `Omega` by `mvStpAction A`. -/
noncomputable def omegaActionCLM (A : CalM) : Omega →L[ℝ] Omega :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ Omega.ofQuot
        (Quotient.lift (fun x ↦ Quotient.mk dimFreeSetoid (mvStpAction A x))
          (fun _ _ hxy ↦ Quotient.sound ((dimFreeSetoid_iff _ _).mpr
            (mvStpAction_congr_vec A ((dimFreeSetoid_iff _ _).mp hxy)))) q.toQuot)
      map_add' := fun a b ↦ by
        induction a using Omega.ind with | h x =>
        induction b using Omega.ind with | h y =>
        rw [Omega.mk_add, Omega.mk_def, Omega.mk_def, Omega.mk_def]
        dsimp only; simp only [Quotient.lift_mk]
        rw [← Omega.mk_def, ← Omega.mk_def, ← Omega.mk_def, Omega.mk_add]
        exact Omega.sound (mvStpAction_vecAdd A x y)
      map_smul' := fun c a ↦ by
        induction a using Omega.ind with | h x =>
        rw [Omega.mk_smul, Omega.mk_def, Omega.mk_def, RingHom.id_apply]
        dsimp only; simp only [Quotient.lift_mk]
        rw [← Omega.mk_def, ← Omega.mk_def, Omega.mk_smul]
        exact congrArg Omega.mk (mvStpAction_vecSmul A c x) }
    (Real.sqrt ((A.1.2.1 : ℝ) / (A.1.1.1 : ℝ) * ∑ i : Fin A.1.1, ∑ j : Fin A.1.2, A.2 i j ^ 2))
    fun q ↦ by
      induction q using Omega.ind with | h x =>
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hq : (Omega.mk x).toQuot = Quotient.mk dimFreeSetoid x := by rw [Omega.mk_def]
      rw [hq, Quotient.lift_mk, ← Omega.mk_def, Omega.norm_mk, Omega.norm_mk]
      exact mvStpAction_vvNorm_le A x

@[simp] theorem omegaActionCLM_apply (A : CalM) (x : DimFreeVec) :
    omegaActionCLM A (Omega.mk x) = Omega.mk (mvStpAction A x) := by
  rw [Omega.mk_def, Omega.mk_def]; rfl
@[simp] theorem omegaActionCLM_one : omegaActionCLM CalM.one = ContinuousLinearMap.id ℝ Omega := by
  ext q; induction q using Omega.ind; simp [one_mvStpAction]
@[simp] theorem omegaActionCLM_mul (A B : CalM) :
    omegaActionCLM (calMMul A B) = (omegaActionCLM A).comp (omegaActionCLM B) := by
  ext q; induction q using Omega.ind; simp [mvStpAction_assoc]

/-- Equivalence relation `A \sim B` on `CalM`: `A ⊗ I_k = B ⊗ I_l` up to dimension casts. -/
def calMEquiv (A B : CalM) : Prop :=
  ∃ (k l : ℕ+) (hm : A.1.1.1 * k.1 = B.1.1.1 * l.1) (hn : A.1.2.1 * k.1 = B.1.2.1 * l.1),
    reindex (finCongr hm) (finCongr hn)
        (kroneckerReindex A.2 (1 : Matrix (Fin k.1) (Fin k.1) ℝ)) =
      kroneckerReindex B.2 (1 : Matrix (Fin l.1) (Fin l.1) ℝ)
/-- Definitional expansion of `calMEquiv`. -/
theorem calMEquiv_def (A B : CalM) :
    calMEquiv A B ↔ ∃ (k l : ℕ+) (hm : A.1.1.1 * k.1 = B.1.1.1 * l.1)
      (hn : A.1.2.1 * k.1 = B.1.2.1 * l.1),
      reindex (finCongr hm) (finCongr hn)
          (kroneckerReindex A.2 (1 : Matrix (Fin k.1) (Fin k.1) ℝ)) =
        kroneckerReindex B.2 (1 : Matrix (Fin l.1) (Fin l.1) ℝ) := Iff.rfl

private lemma calMEquiv_refl (A : CalM) : calMEquiv A A := ⟨1, 1, rfl, rfl, rfl⟩
private lemma calMEquiv_symm {A B : CalM} (h : calMEquiv A B) : calMEquiv B A := by
  rcases h with ⟨k, l, hm, hn, hmat⟩
  refine ⟨l, k, hm.symm, hn.symm, ?_⟩
  ext i j
  have h' := congrFun (congrFun hmat (Fin.cast hm i)) (Fin.cast hn j)
  rw [reindex_apply, submatrix_apply] at h'
  rw [reindex_apply, submatrix_apply]
  exact (congrArg₂ (kroneckerReindex B.2 (1 : Matrix (Fin l.1) (Fin l.1) ℝ))
    (Fin.ext rfl) (Fin.ext rfl)).trans
    (h'.symm.trans (congrArg₂ (kroneckerReindex A.2 (1 : Matrix (Fin k.1) (Fin k.1) ℝ))
      (Fin.ext rfl) (Fin.ext rfl)))

private lemma kroneckerReindex_one_entry {m n k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m * (k₁ * k₂))) (j : Fin (n * (k₁ * k₂))) :
    kroneckerReindex M (1 : Matrix (Fin (k₁ * k₂)) (Fin (k₁ * k₂)) ℝ) i j =
      if i.1 % k₂ = j.1 % k₂ then
        kroneckerReindex M (1 : Matrix (Fin k₁) (Fin k₁) ℝ)
          ⟨i.1 / k₂, by
            rw [Nat.div_lt_iff_lt_mul hk₂, Nat.mul_assoc]
            exact i.isLt⟩
          ⟨j.1 / k₂, by
            rw [Nat.div_lt_iff_lt_mul hk₂, Nat.mul_assoc]
            exact j.isLt⟩
      else 0 := by
  have hdiv_i : i.1 / (k₁ * k₂) = (i.1 / k₂) / k₁ :=
    (congrArg (i.1 / ·) (Nat.mul_comm k₁ k₂)).trans (Nat.div_div_eq_div_mul i.1 k₂ k₁).symm
  have hdiv_j : j.1 / (k₁ * k₂) = (j.1 / k₂) / k₁ :=
    (congrArg (j.1 / ·) (Nat.mul_comm k₁ k₂)).trans (Nat.div_div_eq_div_mul j.1 k₂ k₁).symm
  have hmod_decomp : ∀ x : ℕ, x % (k₁ * k₂) = k₂ * ((x / k₂) % k₁) + x % k₂ := fun x ↦ by
    have hlt : k₂ * ((x / k₂) % k₁) + x % k₂ < k₁ * k₂ := by
      have h1 : (x / k₂) % k₁ + 1 ≤ k₁ := Nat.mod_lt _ hk₁
      have h2 : x % k₂ < k₂ := Nat.mod_lt _ hk₂
      nlinarith
    have heq : x = k₂ * ((x / k₂) % k₁) + x % k₂ + (k₁ * k₂) * ((x / k₂) / k₁) := by
      have hd1 := Nat.div_add_mod x k₂
      have hd2 := Nat.div_add_mod (x / k₂) k₁
      nlinarith
    calc x % (k₁ * k₂)
        = (k₂ * ((x / k₂) % k₁) + x % k₂ + (k₁ * k₂) * ((x / k₂) / k₁)) % (k₁ * k₂) := by
          rw [← heq]
      _ = (k₂ * ((x / k₂) % k₁) + x % k₂) % (k₁ * k₂) := Nat.add_mul_mod_self_left _ _ _
      _ = k₂ * ((x / k₂) % k₁) + x % k₂ := Nat.mod_eq_of_lt hlt
  have hmod_iff : i.1 % (k₁ * k₂) = j.1 % (k₁ * k₂) ↔
      i.1 % k₂ = j.1 % k₂ ∧ (i.1 / k₂) % k₁ = (j.1 / k₂) % k₁ := by
    rw [hmod_decomp i.1, hmod_decomp j.1]
    constructor
    · intro h
      have hrem : (k₂ * ((i.1 / k₂) % k₁) + i.1 % k₂) % k₂ =
          (k₂ * ((j.1 / k₂) % k₁) + j.1 % k₂) % k₂ := congrArg (· % k₂) h
      have hquo : (k₂ * ((i.1 / k₂) % k₁) + i.1 % k₂) / k₂ =
          (k₂ * ((j.1 / k₂) % k₁) + j.1 % k₂) / k₂ := congrArg (· / k₂) h
      rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (Nat.mod_lt _ hk₂), Nat.mod_eq_of_lt (Nat.mod_lt _ hk₂)] at hrem
      rw [Nat.mul_add_div hk₂, Nat.mul_add_div hk₂,
        Nat.div_eq_of_lt (Nat.mod_lt _ hk₂), Nat.div_eq_of_lt (Nat.mod_lt _ hk₂),
        add_zero, add_zero] at hquo
      exact ⟨hrem, hquo⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]
  simp only [kroneckerReindex_apply, Matrix.one_apply, Fin.ext_iff, Fin.modNat, Fin.divNat]
  by_cases h1 : i.1 % k₂ = j.1 % k₂
  · by_cases h2 : (i.1 / k₂) % k₁ = (j.1 / k₂) % k₁
    · have hm : i.1 % (k₁ * k₂) = j.1 % (k₁ * k₂) := hmod_iff.mpr ⟨h1, h2⟩
      simp only [h1, h2, hm, ↓reduceIte, mul_one]
      exact congrArg₂ M (Fin.ext hdiv_i) (Fin.ext hdiv_j)
    · have hm : ¬ i.1 % (k₁ * k₂) = j.1 % (k₁ * k₂) := fun h ↦ h2 (hmod_iff.mp h).2
      simp [h1, h2, hm]
  · have hm : ¬ i.1 % (k₁ * k₂) = j.1 % (k₁ * k₂) := fun h ↦ h1 (hmod_iff.mp h).1
    simp [h1, hm]

private lemma calMEquiv_trans {A B C : CalM} (hab : calMEquiv A B) (hbc : calMEquiv B C) :
    calMEquiv A C := by
  rcases hab with ⟨k₁, l₁, hm₁, hn₁, hmat₁⟩
  rcases hbc with ⟨k₂, l₂, hm₂, hn₂, hmat₂⟩
  have hm : A.1.1.1 * (k₁.1 * k₂.1) = C.1.1.1 * (l₂.1 * l₁.1) := by
    calc A.1.1.1 * (k₁.1 * k₂.1) = (A.1.1.1 * k₁.1) * k₂.1 := by ring
      _ = (B.1.1.1 * l₁.1) * k₂.1 := by rw [hm₁]
      _ = (B.1.1.1 * k₂.1) * l₁.1 := by ring
      _ = (C.1.1.1 * l₂.1) * l₁.1 := by rw [hm₂]
      _ = C.1.1.1 * (l₂.1 * l₁.1) := by ring
  have hn : A.1.2.1 * (k₁.1 * k₂.1) = C.1.2.1 * (l₂.1 * l₁.1) := by
    calc A.1.2.1 * (k₁.1 * k₂.1) = (A.1.2.1 * k₁.1) * k₂.1 := by ring
      _ = (B.1.2.1 * l₁.1) * k₂.1 := by rw [hn₁]
      _ = (B.1.2.1 * k₂.1) * l₁.1 := by ring
      _ = (C.1.2.1 * l₂.1) * l₁.1 := by rw [hn₂]
      _ = C.1.2.1 * (l₂.1 * l₁.1) := by ring
  refine ⟨⟨k₁.1 * k₂.1, Nat.mul_pos k₁.2 k₂.2⟩, ⟨l₂.1 * l₁.1, Nat.mul_pos l₂.2 l₁.2⟩,
    hm, hn, ?_⟩
  ext i j
  rw [reindex_apply, submatrix_apply]
  have hm_B1 : C.1.1.1 * (l₂.1 * l₁.1) = B.1.1.1 * (l₁.1 * k₂.1) := by
    calc C.1.1.1 * (l₂.1 * l₁.1) = (C.1.1.1 * l₂.1) * l₁.1 := by ring
      _ = (B.1.1.1 * k₂.1) * l₁.1 := by rw [hm₂]
      _ = B.1.1.1 * (l₁.1 * k₂.1) := by ring
  have hn_B1 : C.1.2.1 * (l₂.1 * l₁.1) = B.1.2.1 * (l₁.1 * k₂.1) := by
    calc C.1.2.1 * (l₂.1 * l₁.1) = (C.1.2.1 * l₂.1) * l₁.1 := by ring
      _ = (B.1.2.1 * k₂.1) * l₁.1 := by rw [hn₂]
      _ = B.1.2.1 * (l₁.1 * k₂.1) := by ring
  have hm_B2 : C.1.1.1 * (l₂.1 * l₁.1) = B.1.1.1 * (k₂.1 * l₁.1) := by
    rw [hm_B1, mul_comm l₁.1 k₂.1]
  have hn_B2 : C.1.2.1 * (l₂.1 * l₁.1) = B.1.2.1 * (k₂.1 * l₁.1) := by
    rw [hn_B1, mul_comm l₁.1 k₂.1]
  have h1 := kroneckerReindex_one_entry k₁.2 k₂.2 A.2 ((finCongr hm).symm i) ((finCongr hn).symm j)
  have h2 := kroneckerReindex_one_entry l₁.2 k₂.2 B.2 (Fin.cast hm_B1 i) (Fin.cast hn_B1 j)
  have h3 := kroneckerReindex_one_entry k₂.2 l₁.2 B.2 (Fin.cast hm_B2 i) (Fin.cast hn_B2 j)
  have h4 := kroneckerReindex_one_entry l₂.2 l₁.2 C.2 i j
  have hmat1' : ∀ (a : Fin (B.1.1.1 * l₁.1)) (b : Fin (B.1.2.1 * l₁.1)),
      kroneckerReindex A.2 (1 : Matrix (Fin k₁.1) (Fin k₁.1) ℝ)
        ((finCongr hm₁).symm a) ((finCongr hn₁).symm b) =
      kroneckerReindex B.2 (1 : Matrix (Fin l₁.1) (Fin l₁.1) ℝ) a b := fun a b ↦ by
    have h := congrFun (congrFun hmat₁ a) b
    rwa [reindex_apply, submatrix_apply] at h
  have hmat2' : ∀ (a : Fin (C.1.1.1 * l₂.1)) (b : Fin (C.1.2.1 * l₂.1)),
      kroneckerReindex B.2 (1 : Matrix (Fin k₂.1) (Fin k₂.1) ℝ)
        ((finCongr hm₂).symm a) ((finCongr hn₂).symm b) =
      kroneckerReindex C.2 (1 : Matrix (Fin l₂.1) (Fin l₂.1) ℝ) a b := fun a b ↦ by
    have h := congrFun (congrFun hmat₂ a) b
    rwa [reindex_apply, submatrix_apply] at h
  have hstep_A : kroneckerReindex A.2 (1 : Matrix (Fin (k₁.1 * k₂.1)) (Fin (k₁.1 * k₂.1)) ℝ)
      ((finCongr hm).symm i) ((finCongr hn).symm j) =
      kroneckerReindex B.2 (1 : Matrix (Fin (l₁.1 * k₂.1)) (Fin (l₁.1 * k₂.1)) ℝ)
        (Fin.cast hm_B1 i) (Fin.cast hn_B1 j) := by
    rw [h1, h2]
    change (if i.1 % k₂.1 = j.1 % k₂.1 then _ else 0) =
      if i.1 % k₂.1 = j.1 % k₂.1 then _ else 0
    split_ifs with hmod
    · have hBi : i.1 / k₂.1 < B.1.1.1 * l₁.1 := by
        rw [Nat.div_lt_iff_lt_mul k₂.2, mul_assoc, ← hm_B1]; exact i.isLt
      have hBj : j.1 / k₂.1 < B.1.2.1 * l₁.1 := by
        rw [Nat.div_lt_iff_lt_mul k₂.2, mul_assoc, ← hn_B1]; exact j.isLt
      have ha := hmat1' ⟨i.1 / k₂.1, hBi⟩ ⟨j.1 / k₂.1, hBj⟩
      exact (congrArg₂ (kroneckerReindex A.2 (1 : Matrix (Fin k₁.1) (Fin k₁.1) ℝ))
        (Fin.ext rfl) (Fin.ext rfl)).trans
        (ha.trans (congrArg₂ (kroneckerReindex B.2 (1 : Matrix (Fin l₁.1) (Fin l₁.1) ℝ))
          (Fin.ext rfl) (Fin.ext rfl)))
    · rfl
  have hstep_B : kroneckerReindex B.2 (1 : Matrix (Fin (l₁.1 * k₂.1)) (Fin (l₁.1 * k₂.1)) ℝ)
      (Fin.cast hm_B1 i) (Fin.cast hn_B1 j) =
      kroneckerReindex B.2 (1 : Matrix (Fin (k₂.1 * l₁.1)) (Fin (k₂.1 * l₁.1)) ℝ)
        (Fin.cast hm_B2 i) (Fin.cast hn_B2 j) := by
    have hcomm : l₁.1 * k₂.1 = k₂.1 * l₁.1 := Nat.mul_comm _ _
    simp only [kroneckerReindex_apply, Matrix.one_apply, Fin.ext_iff, Fin.divNat, Fin.modNat]
    change B.2 ⟨i.1 / (l₁.1 * k₂.1), _⟩ ⟨j.1 / (l₁.1 * k₂.1), _⟩ *
        (if i.1 % (l₁.1 * k₂.1) = j.1 % (l₁.1 * k₂.1) then 1 else 0) =
      B.2 ⟨i.1 / (k₂.1 * l₁.1), _⟩ ⟨j.1 / (k₂.1 * l₁.1), _⟩ *
        (if i.1 % (k₂.1 * l₁.1) = j.1 % (k₂.1 * l₁.1) then 1 else 0)
    simp_rw [hcomm]
  have hstep_C : kroneckerReindex B.2 (1 : Matrix (Fin (k₂.1 * l₁.1)) (Fin (k₂.1 * l₁.1)) ℝ)
      (Fin.cast hm_B2 i) (Fin.cast hn_B2 j) =
      kroneckerReindex C.2 (1 : Matrix (Fin (l₂.1 * l₁.1)) (Fin (l₂.1 * l₁.1)) ℝ) i j := by
    rw [h3, h4]
    change (if i.1 % l₁.1 = j.1 % l₁.1 then _ else 0) =
      if i.1 % l₁.1 = j.1 % l₁.1 then _ else 0
    split_ifs with hmod
    · have hCi : i.1 / l₁.1 < C.1.1.1 * l₂.1 := by
        rw [Nat.div_lt_iff_lt_mul l₁.2, mul_assoc]; exact i.isLt
      have hCj : j.1 / l₁.1 < C.1.2.1 * l₂.1 := by
        rw [Nat.div_lt_iff_lt_mul l₁.2, mul_assoc]; exact j.isLt
      have ha := hmat2' ⟨i.1 / l₁.1, hCi⟩ ⟨j.1 / l₁.1, hCj⟩
      exact (congrArg₂ (kroneckerReindex B.2 (1 : Matrix (Fin k₂.1) (Fin k₂.1) ℝ))
        (Fin.ext rfl) (Fin.ext rfl)).trans
        (ha.trans (congrArg₂ (kroneckerReindex C.2 (1 : Matrix (Fin l₂.1) (Fin l₂.1) ℝ))
          (Fin.ext rfl) (Fin.ext rfl)))
    · rfl
  exact (hstep_A.trans hstep_B).trans hstep_C

/-- Setoid on `CalM` induced by `calMEquiv`. -/
def calMSetoid : Setoid CalM where
  r := calMEquiv
  iseqv := ⟨calMEquiv_refl, calMEquiv_symm, calMEquiv_trans⟩
@[simp] theorem calMSetoid_iff (A B : CalM) : calMSetoid.r A B ↔ calMEquiv A B := Iff.rfl

/-- Matrix equivalence quotient `\Sigma = {\cal M} / \sim`. -/
structure Sigma : Type where
  ofQuot ::
  /-- Underlying equivalence class in `Quotient calMSetoid`. -/
  toQuot : Quotient calMSetoid
/-- Canonical projection `CalM → Sigma`. -/
def Sigma.mk (A : CalM) : Sigma := Sigma.ofQuot (Quotient.mk calMSetoid A)
/-- Definitional expansion of `Sigma.mk`. -/
theorem Sigma.mk_def (A : CalM) : Sigma.mk A = Sigma.ofQuot (Quotient.mk calMSetoid A) := by rfl
/-- Induction principle on `Sigma`. -/
theorem Sigma.ind {P : Sigma → Prop} (h : ∀ A : CalM, P (Sigma.mk A)) : ∀ s : Sigma, P s
  | ⟨s⟩ => Quotient.ind (motive := fun s' ↦ P (Sigma.ofQuot s')) h s
/-- Quotient equality characterization in `Sigma`. -/
@[simp] theorem Sigma.mk_eq_iff {A B : CalM} : Sigma.mk A = Sigma.mk B ↔ calMEquiv A B :=
  ⟨fun h ↦ (calMSetoid_iff A B).mp (Quotient.exact (congrArg Sigma.toQuot h)),
   fun h ↦ congrArg Sigma.ofQuot (Quotient.sound ((calMSetoid_iff A B).mpr h))⟩
/-- Quotient soundness in `Sigma`. -/
theorem Sigma.sound {A B : CalM} (h : calMEquiv A B) : Sigma.mk A = Sigma.mk B :=
  Sigma.mk_eq_iff.mpr h

/-- Continuous linear action of `Sigma` on `Omega` (`(7.1.10)`). -/
noncomputable def sigmaAction : Sigma → Omega →L[ℝ] Omega := fun s ↦
  Quotient.lift omegaActionCLM (fun A B hab ↦ by
    rcases (calMSetoid_iff A B).mp hab with ⟨k, l, hm, hn, hmat⟩
    ext q; induction q using Omega.ind with | h x =>
    simp only [omegaActionCLM_apply, Omega.mk_eq_iff]
    have hA := mvStpAction_kronecker_one A k x
    have hB := mvStpAction_kronecker_one B l x
    have hAB : mvStpAction ⟨(⟨A.1.1.1 * k.1, Nat.mul_pos A.1.1.2 k.2⟩,
        ⟨A.1.2.1 * k.1, Nat.mul_pos A.1.2.2 k.2⟩),
        kroneckerReindex A.2 (1 : Matrix (Fin k.1) (Fin k.1) ℝ)⟩ x =
        mvStpAction ⟨(⟨B.1.1.1 * l.1, Nat.mul_pos B.1.1.2 l.2⟩,
          ⟨B.1.2.1 * l.1, Nat.mul_pos B.1.2.2 l.2⟩),
          kroneckerReindex B.2 (1 : Matrix (Fin l.1) (Fin l.1) ℝ)⟩ x := by
      have hcal : (⟨(⟨A.1.1.1 * k.1, Nat.mul_pos A.1.1.2 k.2⟩,
          ⟨A.1.2.1 * k.1, Nat.mul_pos A.1.2.2 k.2⟩),
          kroneckerReindex A.2 (1 : Matrix (Fin k.1) (Fin k.1) ℝ)⟩ : CalM) =
          ⟨(⟨B.1.1.1 * l.1, Nat.mul_pos B.1.1.2 l.2⟩,
            ⟨B.1.2.1 * l.1, Nat.mul_pos B.1.2.2 l.2⟩),
            kroneckerReindex B.2 (1 : Matrix (Fin l.1) (Fin l.1) ℝ)⟩ :=
        calM_ext hm hn hmat
      rw [hcal]
    rw [hAB] at hA
    exact dimFreeEquiv_trans (dimFreeEquiv_symm hA) hB) s.toQuot

/-- Definitional expansion of `sigmaAction`. -/
theorem sigmaAction_def (A : CalM) : sigmaAction (Sigma.mk A) = omegaActionCLM A := by
  rw [Sigma.mk_def]; rfl
@[simp] theorem sigmaAction_mk (A : CalM) : sigmaAction (Sigma.mk A) = omegaActionCLM A := by
  rw [Sigma.mk_def]; rfl

/-- Discrete MV-STP S-system trajectory `x(t+1) = A(t) \vec{\ltimes} x(t)` (`(7.1.8)`). -/
def mvTrajectory (A : ℕ → CalM) (x₀ : DimFreeVec) : ℕ → DimFreeVec
  | 0 => x₀
  | t + 1 => mvStpAction (A t) (mvTrajectory A x₀ t)
@[simp] theorem mvTrajectory_zero (A : ℕ → CalM) (x₀ : DimFreeVec) :
    mvTrajectory A x₀ 0 = x₀ := by rfl
@[simp] theorem mvTrajectory_succ (A : ℕ → CalM) (x₀ : DimFreeVec) (t : ℕ) :
    mvTrajectory A x₀ (t + 1) = mvStpAction (A t) (mvTrajectory A x₀ t) := by rfl

/-- Quotient S-system trajectory `\bar{x}(t+1) = \langle A(t)\rangle \vec{\ltimes} \bar{x}(t)`
(`(7.1.11)`). -/
noncomputable def sigmaTrajectory (A : ℕ → Sigma) (x₀ : Omega) : ℕ → Omega
  | 0 => x₀
  | t + 1 => sigmaAction (A t) (sigmaTrajectory A x₀ t)
@[simp] theorem sigmaTrajectory_zero (A : ℕ → Sigma) (x₀ : Omega) :
    sigmaTrajectory A x₀ 0 = x₀ := by rfl
@[simp] theorem sigmaTrajectory_succ (A : ℕ → Sigma) (x₀ : Omega) (t : ℕ) :
    sigmaTrajectory A x₀ (t + 1) = sigmaAction (A t) (sigmaTrajectory A x₀ t) := by rfl

/-- Compatibility between `sigmaTrajectory` and `mvTrajectory`. -/
theorem sigmaTrajectory_mk (A : ℕ → CalM) (x₀ : DimFreeVec) (t : ℕ) :
    sigmaTrajectory (fun k ↦ Sigma.mk (A k)) (Omega.mk x₀) t =
      Omega.mk (mvTrajectory A x₀ t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [sigmaTrajectory_succ, ih, sigmaAction_mk, omegaActionCLM_apply,
      mvTrajectory_succ]

end MonoidAction

end Papers.arxiv_2305_19794
