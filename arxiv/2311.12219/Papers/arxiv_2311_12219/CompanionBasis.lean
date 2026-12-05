/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.DeflatingOrders

/-!
# Stacked Eigenvector Block, Block-Group Decomposition, and Companion Basis `\wt\Phi_\rho`

Formalizes the stacked leading block `[I_{s_\rho}; G_\rho^{(\rho)}]` (`jordanStackIG`), the
Jordan-group row projection `jordanGroupProj` decomposing `\Xi M = \sum_{i=1}^k \Xi_i M_i`, and the
block-companion invariant basis `\wt\Phi_\rho = [Q_1; Q_1\Omega; \dots; Q_1\Omega^{\rho-1}]`
(`jordanCompanionBasis`) characterizing `\Theta_\rho \wt\Phi_\rho = \wt\Phi_\rho \Omega` via
`S_\rho Q_1 = Q_1 \Omega^\rho` for Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Sections 3–4).

## Main declarations

* `Papers.arxiv_2311_12219.jordanStackIG`, `Papers.arxiv_2311_12219.jordanStackIG_def`,
  `Papers.arxiv_2311_12219.jordanStackIG_apply`,
  `Papers.arxiv_2311_12219.jordanStackIG_submatrix_tailTopEquivSum`:
  stacked matrix `[I_{s_\rho}; G_\rho^{(\rho)}]`.
* `Papers.arxiv_2311_12219.jordanGroupProj`, `Papers.arxiv_2311_12219.jordanGroupProj_def`,
  `Papers.arxiv_2311_12219.jordanGroupProj_apply`,
  `Papers.arxiv_2311_12219.xi_mul_eq_sum_jordanColGroup`:
  block-group decomposition `\Xi M = \sum_{i=1}^k \Xi_i M_i`.
* `Papers.arxiv_2311_12219.xi_mul_jordanWtG_apply`,
  `Papers.arxiv_2311_12219.jordanCompanionBasis`,
  `Papers.arxiv_2311_12219.jordanCompanionBasis_def`,
  `Papers.arxiv_2311_12219.jordanCompanionBasis_apply`,
  `Papers.arxiv_2311_12219.xi_mul_jordanWtG_mul_companion`,
  `Papers.arxiv_2311_12219.hatV22_mul_eq_iff_companionBasis`,
  `Papers.arxiv_2311_12219.rank_jordanCompanionBasis_of_rank_eq_card`,
  `Papers.arxiv_2311_12219.jordanW_mul_jordanStackIG`,
  `Papers.arxiv_2311_12219.jordanW_mul_jordanStackIG_mul`:
  companion invariant subspace characterization `(\ref{invphi})`–`(\ref{invs})` and pencil
  deflating identity `line 1583`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`, Section 3):
`lines 1416-1423`, `(\ref{invphi})`–`(\ref{invs})` (`lines 1453-1486`), `lines 1560-1563`, and
`lines 1581-1590`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix
open scoped Matrix

section CompanionBasis

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Stacked leading block `[I_{s_\rho}; G_\rho^{(\rho)}]` indexed by `TailTopIdx s ρ`
(`lines 1416, 1522, 1583`). -/
noncomputable def jordanStackIG (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (TailTopIdx s ρ) (Fin (s ρ)) ℂ :=
  (fromRows (1 : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ)
    (jordanG Ξ Ξc D ρ ρ)).submatrix (tailTopEquivSum s ρ) id

/-- Definitional unfolding of `jordanStackIG`. -/
theorem jordanStackIG_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    jordanStackIG Ξ Ξc D ρ = (fromRows (1 : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ)
      (jordanG Ξ Ξc D ρ ρ)).submatrix (tailTopEquivSum s ρ) id := by rfl

/-- Entrywise formula for `jordanStackIG`. -/
@[simp, grind =]
theorem jordanStackIG_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p : TailTopIdx s ρ) (v : Fin (s ρ)) :
    jordanStackIG Ξ Ξc D ρ p v =
      if p.1.1 = ρ then if (p.2 : ℕ) = (v : ℕ) then 1 else 0
      else if h : ρ < p.1.1 then jordanGBlock Ξ Ξc D ρ ⟨p.1.1, h⟩ ρ p.2 v else 0 := by
  rcases p with ⟨⟨j, hj⟩, u⟩
  rw [jordanStackIG_def, Matrix.submatrix_apply, id_eq]
  by_cases h : j = ρ
  · subst h
    simp [Matrix.one_apply, Fin.ext_iff]
  · have hlt : ρ < j := lt_of_le_of_ne hj (Ne.symm h)
    simp [h, hlt, jordanGBlock_apply]

/-- Reindexing `jordanStackIG` by `(tailTopEquivSum s ρ).symm` recovers `fromRows 1 G_ρ^{(ρ)}`. -/
@[simp]
theorem jordanStackIG_submatrix_tailTopEquivSum (Ξ : Matrix n (JordanIdx s) ℂ)
    (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k) :
    (jordanStackIG Ξ Ξc D ρ).submatrix (tailTopEquivSum s ρ).symm id =
      fromRows (1 : Matrix (Fin (s ρ)) (Fin (s ρ)) ℂ) (jordanG Ξ Ξc D ρ ρ) := by
  ext x v; simp [jordanStackIG_def]

/-- Row subblock `M_i` of `M : Matrix (JordanIdx s) m ℂ` corresponding to the `i`-th Jordan group
`\Xi_i` (`lines 1417, 1522`). -/
def jordanGroupProj {k : ℕ} (s : Fin k → ℕ) (i : Fin k) {m : Type*}
    (M : Matrix (JordanIdx s) m ℂ) : Matrix (Fin (i.1 + 1) × Fin (s i)) m ℂ :=
  Matrix.of fun lu c ↦ M ⟨i, lu.1, lu.2⟩ c

/-- Definitional unfolding of `jordanGroupProj`. -/
theorem jordanGroupProj_def {k : ℕ} (s : Fin k → ℕ) (i : Fin k) {m : Type*}
    (M : Matrix (JordanIdx s) m ℂ) :
    jordanGroupProj s i M = Matrix.of fun lu c ↦ M ⟨i, lu.1, lu.2⟩ c := by rfl

/-- Entrywise formula for `jordanGroupProj`. -/
@[simp, grind =]
theorem jordanGroupProj_apply {k : ℕ} (s : Fin k → ℕ) (i : Fin k) {m : Type*}
    (M : Matrix (JordanIdx s) m ℂ) (lu : Fin (i.1 + 1) × Fin (s i)) (c : m) :
    jordanGroupProj s i M lu c = M ⟨i, lu.1, lu.2⟩ c := by rfl

/-- Block-column decomposition `\Xi M = \sum_{i=1}^k \Xi_i M_i` (`lines 1417, 1522`). -/
theorem xi_mul_eq_sum_jordanColGroup {n' m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (Ξ : Matrix n' (JordanIdx s) ℂ) (M : Matrix (JordanIdx s) m ℂ) :
    Ξ * M = ∑ i : Fin k, jordanColGroup Ξ i * jordanGroupProj s i M := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.sum_apply, jordanColGroup_apply, jordanGroupProj_apply]
  rw [Fintype.sum_sigma]

/-- Product `\Xi \wt G` equals `[\wt\Xi_\rho [I; G_\rho^{(\rho)}]\ \ 0]` (`lines 1416-1417`). -/
theorem xi_mul_jordanWtG_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (r : n) (q : HatIdx2 s ρ) :
    (Ξ * jordanWtG Ξ Ξc D ρ) r q =
      if q.sub.1 = 0 then (jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ) r q.rep else 0 := by
  by_cases hq : q.sub.1 = 0
  · simp only [hq, ↓reduceIte, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine (Fintype.sum_subtype_add_sum_subtype (p := fun j : Fin k ↦ ρ ≤ j)
      (f := fun j ↦ ∑ l : Fin (j.1 + 1), ∑ u : Fin (s j),
        Ξ r ⟨j, l, u⟩ * jordanWtG Ξ Ξc D ρ ⟨j, l, u⟩ q)).symm.trans ?_
    have hlt : ∑ j : { j : Fin k // ¬ ρ ≤ j }, ∑ l : Fin (j.1.1 + 1), ∑ u : Fin (s j.1),
        Ξ r ⟨j.1, l, u⟩ * jordanWtG Ξ Ξc D ρ ⟨j.1, l, u⟩ q = 0 :=
      Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ Finset.sum_eq_zero fun l _ ↦
        Finset.sum_eq_zero fun u _ ↦ by
          have hne : j ≠ ρ := fun he ↦ hj (he ▸ le_rfl)
          have hng : ¬ ρ < j := fun hg ↦ hj hg.le
          simp [jordanWtG_apply, hne, hng]
    rw [add_comm, hlt, zero_add]
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    rw [Finset.sum_eq_single (0 : Fin (j.1 + 1))]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [jordanWtG_apply, jordanStackIG_apply, hq]
    · exact fun l _ hl0 ↦ Finset.sum_eq_zero fun u _ ↦ by
        simp [jordanWtG_apply, Fin.val_eq_zero_iff.not.mpr hl0]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · simp [Matrix.mul_apply, jordanWtG_apply, hq]

/-- Companion invariant basis `\wt\Phi_\rho = [Q_1; Q_1\Omega; \dots; Q_1\Omega^{\rho-1}]`
(`(\ref{whp})`, `line 1463`). -/
def jordanCompanionBasis {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) {m : Type*} [Fintype m]
    [DecidableEq m] (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ) : Matrix (HatIdx2 s ρ) m ℂ :=
  Matrix.of fun p c ↦ (Q₁ * Ω ^ p.sub.1) p.rep c

/-- Definitional unfolding of `jordanCompanionBasis`. -/
theorem jordanCompanionBasis_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) {m : Type*} [Fintype m]
    [DecidableEq m] (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ) :
    jordanCompanionBasis s ρ Q₁ Ω = Matrix.of fun p c ↦ (Q₁ * Ω ^ p.sub.1) p.rep c := by rfl

/-- Entrywise formula for `jordanCompanionBasis`. -/
@[simp, grind =]
theorem jordanCompanionBasis_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) {m : Type*} [Fintype m]
    [DecidableEq m] (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ) (p : HatIdx2 s ρ) (c : m) :
    jordanCompanionBasis s ρ Q₁ Ω p c = (Q₁ * Ω ^ p.sub.1) p.rep c := by rfl

/-- Leading constant product `\Xi \wt G \wt\Phi_\rho = \wt\Xi_\rho [I; G_\rho^{(\rho)}] Q_1`
(`lines 1560-1563`). -/
theorem xi_mul_jordanWtG_mul_companion {m : Type*} [Fintype m] [DecidableEq m]
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k)
    (Q₁ : Matrix (Fin (s ρ)) m ℂ) (Ω : Matrix m m ℂ) :
    Ξ * jordanWtG Ξ Ξc D ρ * jordanCompanionBasis s ρ Q₁ Ω =
      jordanWtXi Ξ ρ * jordanStackIG Ξ Ξc D ρ * Q₁ := by
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
    (Ξ * jordanWtG Ξ Ξc D ρ) r ⟨x.1, x.2⟩ *
      jordanCompanionBasis s ρ Q₁ Ω ⟨x.1, x.2⟩ c) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (ρ.1 + 1))]
  · simp [xi_mul_jordanWtG_apply]
  · exact fun l _ hl0 ↦ Finset.sum_eq_zero fun v _ ↦ by
      simp [xi_mul_jordanWtG_apply, Fin.val_eq_zero_iff.not.mpr hl0]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Companion invariant subspace characterization (`(\ref{invphi})`–`(\ref{invs})`,
`lines 1456-1468`): `\Theta_\rho \Phi = \Phi \Omega` holds if and only if
`\Phi = [Q_1; Q_1\Omega; \dots; Q_1\Omega^\rho]` with `S_\rho Q_1 = Q_1 \Omega^{\rho+1}`
(where `\rho.1 + 1` is the 1-based Jordan block size). -/
theorem hatV22_mul_eq_iff_companionBasis {m : Type*} [Fintype m] [DecidableEq m]
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k)
    (Φ : Matrix (HatIdx2 s ρ) m ℂ) (Ω : Matrix m m ℂ) :
    hatV22 Ξ Ξc D ρ * Φ = Φ * Ω ↔
      ∃ Q₁ : Matrix (Fin (s ρ)) m ℂ,
        Φ = jordanCompanionBasis s ρ Q₁ Ω ∧
        jordanS Ξ Ξc D ρ ρ * Q₁ = Q₁ * Ω ^ (ρ.1 + 1) := by
  constructor
  · intro hΦ
    let Q₁ : Matrix (Fin (s ρ)) m ℂ := Matrix.of fun u c ↦ Φ ⟨0, u⟩ c
    have hrow : ∀ (d : ℕ) (hd : d < ρ.1 + 1) (u : Fin (s ρ)) (c : m),
        Φ ⟨⟨d, hd⟩, u⟩ c = (Q₁ * Ω ^ d) u c := by
      intro d
      induction d with
      | zero => intro hd u c; simp [Q₁]
      | succ d ih =>
        intro hd u c
        have hd' : d < ρ.1 + 1 := Nat.lt_of_succ_lt hd
        have hlhs : (hatV22 Ξ Ξc D ρ * Φ) ⟨⟨d, hd'⟩, u⟩ c = Φ ⟨⟨d + 1, hd⟩, u⟩ c := by
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨⟨d + 1, hd⟩, u⟩]
          · simp [hatV22_apply, jordanTheta_apply]
          · intro q _ hq
            rw [hatV22_apply, jordanTheta_apply]
            by_cases h1 : d + 1 = q.sub.1
            · have hrep : u ≠ q.rep := fun hr ↦ hq (HatIdx2.ext (Fin.ext h1) hr).symm
              simp [h1, hrep]
            · simp [h1, show d ≠ ρ.1 by omega]
          · exact fun hm ↦ absurd (Finset.mem_univ _) hm
        have heq := congrFun (congrFun hΦ ⟨⟨d, hd'⟩, u⟩) c
        rw [hlhs, Matrix.mul_apply] at heq
        rw [heq, pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [ih hd' u x]
    refine ⟨Q₁, ?_, ?_⟩
    · ext ⟨⟨d, hd⟩, u⟩ c; simpa using hrow d hd u c
    · ext u c
      have hlast := congrFun (congrFun hΦ ⟨Fin.last ρ.1, u⟩) c
      have hlhs : (hatV22 Ξ Ξc D ρ * Φ) ⟨Fin.last ρ.1, u⟩ c = (jordanS Ξ Ξc D ρ ρ * Q₁) u c := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
          hatV22 Ξ Ξc D ρ ⟨Fin.last ρ.1, u⟩ ⟨x.1, x.2⟩ * Φ ⟨x.1, x.2⟩ c) (fun _ ↦ rfl)).trans ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (ρ.1 + 1))]
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp [hatV22_apply, jordanTheta_apply, Q₁]
        · exact fun l _ hl0 ↦ Finset.sum_eq_zero fun v _ ↦ by
            have hne1 : ρ.1 + 1 ≠ l.1 := by have := l.isLt; omega
            simp [hatV22_apply, jordanTheta_apply, hne1, Fin.val_eq_zero_iff.not.mpr hl0]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      rw [hlhs] at hlast
      rw [hlast, pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦
        congrArg (· * Ω x c) (hrow ρ.1 (Nat.lt_succ_self ρ.1) u x)
  · rintro ⟨Q₁, rfl, hSQ⟩
    ext ⟨⟨d, hd⟩, u⟩ c
    by_cases hlt : d + 1 < ρ.1 + 1
    · have hlhs : (hatV22 Ξ Ξc D ρ * jordanCompanionBasis s ρ Q₁ Ω) ⟨⟨d, hd⟩, u⟩ c =
          (Q₁ * Ω ^ (d + 1)) u c := by
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨⟨d + 1, hlt⟩, u⟩]
        · simp [hatV22_apply, jordanTheta_apply]
        · intro q _ hq
          rw [hatV22_apply, jordanTheta_apply]
          by_cases h1 : d + 1 = q.sub.1
          · have hrep : u ≠ q.rep := fun hr ↦ hq (HatIdx2.ext (Fin.ext h1) hr).symm
            simp [h1, hrep]
          · simp [h1, show d ≠ ρ.1 by omega]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      rw [hlhs, pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      simp
    · have hd_eq : d = ρ.1 := by omega
      subst hd_eq
      have hlhs : (hatV22 Ξ Ξc D ρ * jordanCompanionBasis s ρ Q₁ Ω) ⟨⟨ρ.1, hd⟩, u⟩ c =
          (jordanS Ξ Ξc D ρ ρ * Q₁) u c := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine (Fintype.sum_equiv (hatIdx2Equiv s ρ) _ (fun x ↦
          hatV22 Ξ Ξc D ρ ⟨⟨ρ.1, hd⟩, u⟩ ⟨x.1, x.2⟩ *
            jordanCompanionBasis s ρ Q₁ Ω ⟨x.1, x.2⟩ c) (fun _ ↦ rfl)).trans ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (ρ.1 + 1))]
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp [hatV22_apply, jordanTheta_apply]
        · exact fun l _ hl0 ↦ Finset.sum_eq_zero fun v _ ↦ by
            have hne1 : ρ.1 + 1 ≠ l.1 := by have := l.isLt; omega
            simp [hatV22_apply, jordanTheta_apply, hne1, Fin.val_eq_zero_iff.not.mpr hl0]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      rw [hlhs, hSQ, pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      simp

/-- Full column rank of `Q₁` implies full column rank of `jordanCompanionBasis s ρ Q₁ Ω`
(`line 1480`). -/
theorem rank_jordanCompanionBasis_of_rank_eq_card {k : ℕ} {s : Fin k → ℕ} {ρ : Fin k}
    {m : Type*} [Fintype m] [DecidableEq m] {Q₁ : Matrix (Fin (s ρ)) m ℂ} {Ω : Matrix m m ℂ}
    (hQ₁ : Q₁.rank = Fintype.card m) :
    (jordanCompanionBasis s ρ Q₁ Ω).rank = Fintype.card m := by
  refine le_antisymm (rank_le_card_width _) ?_
  have hproj : (Matrix.of fun (u : Fin (s ρ)) (p : HatIdx2 s ρ) ↦
      if p.sub.1 = 0 ∧ u = p.rep then (1 : ℂ) else 0) * jordanCompanionBasis s ρ Q₁ Ω = Q₁ := by
    ext u c
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, u⟩]
    · simp
    · intro p _ hp
      by_cases h0 : p.sub.1 = 0
      · have hsub : p.sub = 0 := Fin.ext h0
        have hrep : u ≠ p.rep := fun hr ↦ hp (HatIdx2.ext hsub.symm hr).symm
        simp [h0, hrep]
      · have hne : p.sub ≠ 0 := Fin.val_eq_zero_iff.not.mp h0
        simp [hne]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [← hQ₁]
  conv_lhs => rw [← hproj]
  exact rank_mul_le_right _ _

/-- Pencil identity `W_\rho [I; G_\rho^{(\rho)}] = U_{\mathrm{pen}} [I; G_\rho^{(\rho)}] S_\rho`
under `IsUnit (jordanWSucc Ξ Ξc D ρ)` (`(\ref{factw})`, `line 1583`). -/
theorem jordanW_mul_jordanStackIG {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ)) :
    jordanW Ξ Ξc D ρ * jordanStackIG Ξ Ξc D ρ =
      jordanPenU s ρ * jordanStackIG Ξ Ξc D ρ * jordanS Ξ Ξc D ρ ρ := by
  let e := (tailTopEquivSum s ρ).symm
  have hsub : ∀ A : Matrix (TailTopIdx s ρ) (TailTopIdx s ρ) ℂ,
      (A * jordanStackIG Ξ Ξc D ρ).submatrix e id =
        A.submatrix e e * (jordanStackIG Ξ Ξc D ρ).submatrix e id := fun A ↦ by
    ext x v
    rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ by simp [e]
  have heq : (jordanW Ξ Ξc D ρ * jordanStackIG Ξ Ξc D ρ).submatrix e id =
      (jordanPenU s ρ * jordanStackIG Ξ Ξc D ρ * jordanS Ξ Ξc D ρ ρ).submatrix e id := by
    rw [hsub, jordanW_factorization hWSucc, jordanStackIG_submatrix_tailTopEquivSum,
      show (jordanPenU s ρ * jordanStackIG Ξ Ξc D ρ * jordanS Ξ Ξc D ρ ρ).submatrix e id =
        (jordanPenU s ρ * jordanStackIG Ξ Ξc D ρ).submatrix e id * jordanS Ξ Ξc D ρ ρ by
          ext x v; simp [Matrix.mul_apply],
      hsub, jordanPenU_submatrix, jordanStackIG_submatrix_tailTopEquivSum]
    ext (u | p) v <;>
      simp [fromBlocks_multiply, fromBlocks_mul_fromRows]
  ext p v
  simpa [e] using congrFun (congrFun heq (tailTopEquivSum s ρ p)) v

/-- Generalized deflating identity
`W_\rho [I; G_\rho^{(\rho)}] Q_1 = U_{\mathrm{pen}} [I; G_\rho^{(\rho)}] Q_1 \Omega^{\rho+1}`
(`line 1583`). -/
theorem jordanW_mul_jordanStackIG_mul {m : Type*} [Fintype m] [DecidableEq m]
    {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ} {D : Matrix n n ℂ} {ρ : Fin k}
    {Q₁ : Matrix (Fin (s ρ)) m ℂ} {Ω : Matrix m m ℂ}
    (hWSucc : IsUnit (jordanWSucc Ξ Ξc D ρ))
    (hSQ : jordanS Ξ Ξc D ρ ρ * Q₁ = Q₁ * Ω ^ (ρ.1 + 1)) :
    jordanW Ξ Ξc D ρ * (jordanStackIG Ξ Ξc D ρ * Q₁) =
      jordanPenU s ρ * (jordanStackIG Ξ Ξc D ρ * Q₁) * Ω ^ (ρ.1 + 1) := by
  rw [← Matrix.mul_assoc, jordanW_mul_jordanStackIG hWSucc, Matrix.mul_assoc _ (jordanS _ _ _ _ _),
    hSQ]
  simp only [Matrix.mul_assoc]

end CompanionBasis

end Papers.arxiv_2311_12219
