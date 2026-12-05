module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhou Qiu, E. Alper Yıldırım, "Polyhedral
   Properties of RLT Relaxations of Nonconvex Quadratic Programs and Their Implications on Exact
   Relaxations", arXiv:2303.15073, https://arxiv.org/abs/2303.15073, DOI:
   https://doi.org/10.1007/s10107-024-02070-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15073.Exactness
public import Papers.arxiv_2303_15073.MidpointOptimality

/-!
# Algorithmic Constructions of QP Instances with Exact, Inexact, or Unbounded RLT Relaxations

Formalizes Section 6 of `arXiv:2303.15073`:
- Subsection 6.1 (`\eqref{unb_RLT}`): `rltOptVal_eq_bot_iff_exists_rltRecession_neg` and
  `rltOptVal_eq_bot_of_recession_dir` characterizing unbounded `(RLT)` relaxations via recession
  directions.
- Subsection 6.2: `exact_rlt_of_dual_support_at_minimalFace` and
  `exists_exact_rlt_obj_of_mem_minimalFace` constructing QP instances with exact `(RLT)`
  relaxations and predetermined optimal solutions on a minimal face.
- Subsection 6.3: `exists_inexact_rlt_obj_of_two_extremePoints`,
  `inexact_rlt_of_two_minimalFaces` (Lemma 6.1 `\label{inexact_RLT_minimal_faces}`),
  `exists_inexact_rlt_obj_of_two_minimalFaces`, and `example_min_face_rlt_inexact` (Example 6.1
  `\label{Ex_min_face_RLT}`) constructing finite inexact `(RLT)` relaxations from two distinct
  vertices or minimal faces.
- Subsection 6.4: `rltOptVal_eq_qpOptVal_or_eq_bot_of_unique_minimalFace` (Lemma 6.2
  `\label{one_min_face}`) and `extremePoints_rltFeasible_eq_singleton_of_unique_extremePoint`
  (Corollary 6.1 `\label{one_vertex_cor}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix

/-! ### Subsection 6.1: Unbounded RLT relaxations -/

section UnboundedRLT

/-- **Equation `\eqref{unb_RLT}`**: for nonempty `qpFeasible G g H h`, `rltOptVal Q c G g H h = ⊥`
if and only if `rltRecession G g H h` contains a direction `(d, D)` with `rltObj Q c (d, D) < 0`. -/
theorem rltOptVal_eq_bot_iff_exists_rltRecession_neg
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty) :
    rltOptVal Q c G g H h = ⊥ ↔
      ∃ (d : n → ℝ) (D : Matrix.SymmFrobenius n),
        (d, D) ∈ rltRecession G g H h ∧ rltObj Q c (d, D) < 0 := by
  classical
  have hne_rlt : (rltFeasible G g H h).Nonempty := (nonempty_rltFeasible_iff G g H h).mpr hne
  rw [rltOptVal_eq_bot_iff]
  constructor
  · intro hunb
    by_contra hno; push Not at hno
    obtain ⟨s, _, z_rep, hs, _, _, _, _, hdecomp⟩ :=
      exists_minimalFace_reps_rltFeasible_decomp hne_rlt
    let i₀ : Fin s := ⟨0, hs⟩
    let M : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ rltObj Q c (z_rep i))
    obtain ⟨z, hz_mem, hz_lt⟩ := hunb M
    rw [hdecomp] at hz_mem
    obtain ⟨w, hw, r, hr, rfl⟩ := hz_mem
    have hw_ge : M ≤ rltObj Q c w := by
      have hsub : convexHull ℝ (Set.range z_rep) ⊆ {y | M ≤ rltObj Q c y} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨i, rfl⟩
          exact Finset.inf'_le (fun j ↦ rltObj Q c (z_rep j)) (Finset.mem_univ i)
        · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
          change M ≤ rltObj Q c (a • y₁ + b • y₂)
          rw [rltObj_add, rltObj_smul, rltObj_smul]
          have h1 : a * M ≤ a * rltObj Q c y₁ := mul_le_mul_of_nonneg_left hy₁ ha
          have h2 : b * M ≤ b * rltObj Q c y₂ := mul_le_mul_of_nonneg_left hy₂ hb
          linarith [show a * M + b * M = M by linear_combination M * hab]
      exact hsub hw
    have hr_nn : 0 ≤ rltObj Q c r := hno r.1 r.2 hr
    rw [rltObj_add] at hz_lt
    linarith
  · rintro ⟨d, D, hrec, hneg⟩ M
    obtain ⟨z₀, hz₀⟩ := hne_rlt
    let t : ℝ := max 0 ((rltObj Q c z₀ - M + 1) / (-rltObj Q c (d, D)))
    have ht_nn : 0 ≤ t := le_max_left 0 _
    refine ⟨z₀ + t • (d, D), add_smul_mem_rltFeasible hz₀ hrec ht_nn, ?_⟩
    rw [rltObj_add, rltObj_smul]
    have hmul : rltObj Q c z₀ - M + 1 ≤ t * (-rltObj Q c (d, D)) := by
      have h : (rltObj Q c z₀ - M + 1) / (-rltObj Q c (d, D)) ≤ t := le_max_right 0 _
      exact (div_le_iff₀ (neg_pos.mpr hneg)).mp h
    linarith

/-- Sufficient recession-direction certificate for unboundedness of `(RLT)`: if `x ∈ qpFeasible`
and `d ∈ qpRecession` satisfy `d ⬝ᵥ (Q.toMatrix *ᵥ x + c) < 0`, then `rltOptVal = ⊥`. -/
theorem rltOptVal_eq_bot_of_recession_dir
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h)
    {d : n → ℝ} (hd : d ∈ qpRecession G H)
    (hneg : d ⬝ᵥ (Q.toMatrix *ᵥ x + c) < 0) :
    rltOptVal Q c G g H h = ⊥ := by
  refine (rltOptVal_eq_bot_iff_exists_rltRecession_neg ⟨x, hx⟩).mpr
    ⟨d, (2 : ℝ) • symmCross x d, two_smul_symmCross_mem_rltRecession hx hd, ?_⟩
  have hsym : x ⬝ᵥ (Q.toMatrix *ᵥ d) = d ⬝ᵥ (Q.toMatrix *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [Q.toMatrix_apply_comm b a]; ring
  have hcd : c ⬝ᵥ d = d ⬝ᵥ c := dotProduct_comm c d
  have hobj : rltObj Q c (d, (2 : ℝ) • symmCross x d) = d ⬝ᵥ (Q.toMatrix *ᵥ x + c) := by
    rw [rltObj_def]
    dsimp only
    rw [inner_smul_right, inner_symmCross]
    simp only [dotProduct_add, hsym, hcd]; ring
  rwa [hobj]

end UnboundedRLT

/-! ### Subsection 6.2: Algorithmic construction of instances with an exact RLT relaxation -/

section ExactConstructions

/-- **Subsection 6.2**: if `v` lies on a minimal face `F₀` of `qpFeasible G g H h` and `(RLT-D)`
admits a dual witness `(u, w, R, S)` whose `u` and `S` vanish on inequalities strictly inactive
at `v`, then `(RLT)` is exact and every point of `F₀` minimizes `(QP)`. -/
theorem exact_rlt_of_dual_support_at_minimalFace
    {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {F₀ : Set (n → ℝ)} (hF₀ : IsMinimalFace (qpFeasible G g H h) F₀)
    {v : n → ℝ} (hv : v ∈ F₀)
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S)
    (hu_zero : ∀ i, (Gᵀ *ᵥ v) i < g i → u i = 0)
    (hS_zero : ∀ i j, (Gᵀ *ᵥ v) i < g i → (Gᵀ *ᵥ v) j < g j → S.toMatrix i j = 0) :
    IsMinOn (rltObj Q c) (rltFeasible G g H h) (v, symmOuter v) ∧
      rltOptVal Q c G g H h = qpOptVal Q c G g H h ∧
      ∀ x ∈ F₀, IsMinOn (qpObj Q c) (qpFeasible G g H h) x := by
  have hv_qp : v ∈ qpFeasible G g H h := hF₀.isFace.subset hv
  have hv_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) (v, symmOuter v) :=
    (isMinOn_symmOuter_rltFeasible_iff_of_mem hv_qp).mpr ⟨u, w, R, S, hd, hu_zero, hS_zero⟩
  have hrlt_eq : rltOptVal Q c G g H h = (qpObj Q c v : EReal) := by
    rw [← (isMinOn_iff_rltObj_eq_rltOptVal (symmOuter_mem_rltFeasible hv_qp)).mp hv_min,
      rltObj_symmOuter]
  have hexact : rltOptVal Q c G g H h = qpOptVal Q c G g H h := by
    refine le_antisymm (rltOptVal_le_qpOptVal Q c G g H h) ?_
    rw [hrlt_eq]; exact qpOptVal_le_of_mem hv_qp
  have hfin : qpOptVal Q c G g H h ≠ ⊤ ∧ qpOptVal Q c G g H h ≠ ⊥ := by
    rw [← hexact, hrlt_eq]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  exact ⟨hv_min, hexact,
    (rltOptVal_eq_qpOptVal_iff_exists_minimalFace_isMinOn ⟨v, hv_qp⟩ hfin).2
      hexact F₀ hF₀ ⟨v, hv, hv_min⟩⟩

/-- **Subsection 6.2 (objective synthesis)**: given `v ∈ F₀` on a minimal face `F₀`, any
nonnegative `u` and `S` supported on `activeIneq G g v`, and arbitrary `(w, R)`, defining
`Q = Rᵀ Hᵀ + H R + G S Gᵀ` and `c = -G u + H w - Rᵀ h - G S g` yields an exact `(RLT)` instance
in which every `x ∈ F₀` minimizes `(QP)`. -/
theorem exists_exact_rlt_obj_of_mem_minimalFace
    {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {F₀ : Set (n → ℝ)} (hF₀ : IsMinimalFace (qpFeasible G g H h) F₀)
    {v : n → ℝ} (hv : v ∈ F₀)
    {u : m → ℝ} (hu_nn : 0 ≤ u) (hu_zero : ∀ i, (Gᵀ *ᵥ v) i < g i → u i = 0)
    {S : Matrix.SymmFrobenius m} (hS_nn : ∀ i j, 0 ≤ S.toMatrix i j)
    (hS_zero : ∀ i j, (Gᵀ *ᵥ v) i < g i → (Gᵀ *ᵥ v) j < g j → S.toMatrix i j = 0)
    (w : p → ℝ) (R : Matrix p n ℝ) :
    ∃ (Q : Matrix.SymmFrobenius n) (c : n → ℝ),
      IsRLTDualFeasible Q c G g H h u w R S ∧
      rltOptVal Q c G g H h = qpOptVal Q c G g H h ∧
      ∀ x ∈ F₀, IsMinOn (qpObj Q c) (qpFeasible G g H h) x := by
  have hQsymm : (Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul]
    have h1 : (∑ j : p, R j b * H a j) + ∑ j : p, H b j * R j a =
        (∑ j : p, R j a * H b j) + ∑ j : p, H a j * R j b := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ j : m, ∑ i : m, G b i * S.toMatrix i j * G a j) =
        ∑ j : m, ∑ i : m, G a i * S.toMatrix i j * G b j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [S.toMatrix_apply_comm j i]; ring
    linarith
  let Q : Matrix.SymmFrobenius n :=
    Matrix.SymmFrobenius.ofIsSymm (Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ) hQsymm
  let c : n → ℝ := -G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g)
  have hd : IsRLTDualFeasible Q c G g H h u w R S := ⟨hu_nn, hS_nn, rfl, rfl⟩
  obtain ⟨_, hexact, hmin⟩ :=
    exact_rlt_of_dual_support_at_minimalFace hF₀ hv hd hu_zero hS_zero
  exact ⟨Q, c, hd, hexact, hmin⟩

end ExactConstructions

/-! ### Subsection 6.3: Algorithmic construction of instances with finite inexact RLT
relaxations -/

section InexactConstructions

private noncomputable def twoPointDualU {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (v₁ v₂ : n → ℝ) : m → ℝ :=
  fun i ↦ by
    classical
    exact if (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i then 1 else 0

private noncomputable def twoPointDualS {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (v₁ v₂ : n → ℝ) : Matrix.SymmFrobenius m :=
  @Matrix.SymmFrobenius.ofIsSymm m
    (Matrix.of fun i j ↦ by
      classical
      exact if ((Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₁) j = g j) ∨
        ((Gᵀ *ᵥ v₂) i = g i ∧ (Gᵀ *ᵥ v₂) j = g j) then 1 else 0)
    (by
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        exact h2 (h1.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩))
      · exfalso
        exact h1 (h2.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩))
      · rfl)

private lemma twoPointDual_props {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (v₁ v₂ : n → ℝ) :
    let u := twoPointDualU G g v₁ v₂
    let S := twoPointDualS G g v₁ v₂
    (0 ≤ u) ∧
    (∀ i j, 0 ≤ S.toMatrix i j) ∧
    (∀ i, ¬((Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i) → u i = 0) ∧
    (∀ i j,
      (((Gᵀ *ᵥ v₁) i < g i ∧ (Gᵀ *ᵥ v₂) j < g j) ∨
        ((Gᵀ *ᵥ v₂) i < g i ∧ (Gᵀ *ᵥ v₁) j < g j)) →
        S.toMatrix i j = 0) ∧
    (∀ i, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i → 0 < u i) ∧
    (∀ i j, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i →
      (Gᵀ *ᵥ v₁) j = g j ∧ (Gᵀ *ᵥ v₂) j = g j → 0 < S.toMatrix i j) ∧
    (∀ i j, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i →
      (Gᵀ *ᵥ v₁) j = g j ∧ (Gᵀ *ᵥ v₂) j < g j → 0 < S.toMatrix i j) ∧
    (∀ i j, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i →
      (Gᵀ *ᵥ v₁) j < g j ∧ (Gᵀ *ᵥ v₂) j = g j → 0 < S.toMatrix i j) ∧
    (∀ i j, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i < g i →
      (Gᵀ *ᵥ v₁) j = g j ∧ (Gᵀ *ᵥ v₂) j < g j → 0 < S.toMatrix i j) ∧
    (∀ i j, (Gᵀ *ᵥ v₁) i < g i ∧ (Gᵀ *ᵥ v₂) i = g i →
      (Gᵀ *ᵥ v₁) j < g j ∧ (Gᵀ *ᵥ v₂) j = g j → 0 < S.toMatrix i j) := by
  classical
  have hu_apply (i : m) : twoPointDualU G g v₁ v₂ i =
      if (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i then 1 else 0 := rfl
  have hS_apply (i j : m) : (twoPointDualS G g v₁ v₂).toMatrix i j =
      if ((Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₁) j = g j) ∨
        ((Gᵀ *ᵥ v₂) i = g i ∧ (Gᵀ *ᵥ v₂) j = g j) then 1 else 0 := rfl
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i hi ↦ ?_, fun i j hij ↦ ?_, fun i hi ↦ ?_,
    fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_,
    fun i j hi hj ↦ ?_⟩
  · simp only [hu_apply]; split_ifs <;> norm_num
  · simp only [hS_apply]; split_ifs <;> norm_num
  · simp only [hu_apply]; split_ifs; rfl
  · simp only [hS_apply]; split_ifs with hc
    · exfalso
      rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
      · rcases hij with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> linarith
      · rcases hij with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;> linarith
    · rfl
  · simp only [hu_apply]; split_ifs; norm_num
  · simp only [hS_apply]; split_ifs with hc
    · norm_num
    · exact False.elim (hc (Or.inl ⟨hi.1, hj.1⟩))
  · simp only [hS_apply]; split_ifs with hc
    · norm_num
    · exact False.elim (hc (Or.inl ⟨hi.1, hj.1⟩))
  · simp only [hS_apply]; split_ifs with hc
    · norm_num
    · exact False.elim (hc (Or.inr ⟨hi.2, hj.2⟩))
  · simp only [hS_apply]; split_ifs with hc
    · norm_num
    · exact False.elim (hc (Or.inl ⟨hi.1, hj.1⟩))
  · simp only [hS_apply]; split_ifs with hc
    · norm_num
    · exact False.elim (hc (Or.inr ⟨hi.2, hj.2⟩))

/-- **Subsection 6.3 (two vertices)**: if `qpFeasible G g H h` has two distinct extreme points
`v₁ ≠ v₂`, then there exists `(Q, c)` for which `(RLT)` has a finite strictly inexact lower bound
`⊥ < rltOptVal Q c G g H h < qpOptVal Q c G g H h`. -/
theorem exists_inexact_rlt_obj_of_two_extremePoints
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v₁ v₂ : n → ℝ}
    (hv₁ : v₁ ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    (hv₂ : v₂ ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    (hne : v₁ ≠ v₂) :
    ∃ (Q : Matrix.SymmFrobenius n) (c : n → ℝ),
      ⊥ < rltOptVal Q c G g H h ∧ rltOptVal Q c G g H h < qpOptVal Q c G g H h := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite p
  let u := twoPointDualU G g v₁ v₂
  let S := twoPointDualS G g v₁ v₂
  have hQsymm : (G * S.toMatrix * Gᵀ).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [S.toMatrix_apply_comm j i]; ring
  let Q : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.ofIsSymm (G * S.toMatrix * Gᵀ) hQsymm
  let c : n → ℝ := -G *ᵥ u - G *ᵥ (S.toMatrix *ᵥ g)
  obtain ⟨hu_nn, hS_nn, hu_z, hS_z, hu_p, hS00, hS01, hS02, hS11, hS22⟩ :=
    twoPointDual_props G g v₁ v₂
  have hd : IsRLTDualFeasible Q c G g H h u 0 0 S := by
    refine ⟨hu_nn, hS_nn, ?_, ?_⟩
    · simp [c]
    · simp [Q]
  let z₀ := ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂)
  have hz₀_rlt : z₀ ∈ rltFeasible G g H h := symmCross_mem_rltFeasible hv₁.1 hv₂.1
  have hz₀_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) z₀ :=
    (isMinOn_symmCross_rltFeasible_iff hv₁ hv₂).mpr ⟨u, 0, 0, S, hd, hu_z, hS_z⟩
  have hrlt_eq : rltOptVal Q c G g H h = (rltObj Q c z₀ : EReal) :=
    ((isMinOn_iff_rltObj_eq_rltOptVal hz₀_rlt).mp hz₀_min).symm
  have hgt_bot : ⊥ < rltOptVal Q c G g H h := by rw [hrlt_eq]; exact EReal.bot_lt_coe _
  refine ⟨Q, c, hgt_bot, lt_of_le_of_ne (rltOptVal_le_qpOptVal Q c G g H h) fun hexact ↦ ?_⟩
  have hfin : qpOptVal Q c G g H h ≠ ⊤ ∧ qpOptVal Q c G g H h ≠ ⊥ := by
    rw [← hexact, hrlt_eq]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  obtain ⟨F₀, hF₀, v, hv, hv_min⟩ :=
    (rltOptVal_eq_qpOptVal_iff_exists_minimalFace_isMinOn ⟨v₁, hv₁.1⟩ hfin).1.mp hexact
  have heq_z₀ := eq_symmCross_of_isMinOn_of_pos hv₁ hv₂ hne hd hu_z hS_z hu_p
    hS00 hS01 hS02 hS11 hS22 (symmOuter_mem_rltFeasible (hF₀.isFace.subset hv)) hv_min
  have hv_eq : v = (1 / 2 : ℝ) • (v₁ + v₂) := congrArg Prod.fst heq_z₀
  have hX_eq : symmOuter v = symmCross v₁ v₂ := congrArg Prod.snd heq_z₀
  rw [hv_eq] at hX_eq
  have hdiff_zero : symmOuter (v₁ - v₂) = 0 := by
    ext a b
    have h1 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hX_eq) a) b
    simp only [toMatrix_symmOuter_apply, toMatrix_symmCross_apply, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul, map_zero, Matrix.zero_apply] at h1 ⊢
    linarith
  have hdiag (a : n) : (v₁ - v₂) a = 0 := by
    have h1 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hdiff_zero) a) a
    simp only [toMatrix_symmOuter_apply, map_zero, Matrix.zero_apply] at h1
    exact mul_self_eq_zero.mp h1
  exact hne (sub_eq_zero.mp (funext hdiag))

/-- **Lemma 6.1**: if `F₁ ≠ F₂` are two distinct minimal
faces of `qpFeasible G g H h` with `v₁ ∈ F₁` and `v₂ ∈ F₂`, and `(u, w, R, S)` is dual-feasible
for `(RLT-D)` with the midpoint cross support pattern and `u > 0` on block `(0)` and `S > 0` on
blocks `(1, 1)` and `(2, 2)`, then `(RLT)` is finite and strictly inexact:
`⊥ < rltOptVal Q c G g H h < qpOptVal Q c G g H h`. -/
theorem inexact_rlt_of_two_minimalFaces
    {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {F₁ F₂ : Set (n → ℝ)}
    (hF₁ : IsMinimalFace (qpFeasible G g H h) F₁)
    (hF₂ : IsMinimalFace (qpFeasible G g H h) F₂)
    (hne_F : F₁ ≠ F₂) {v₁ v₂ : n → ℝ} (hv₁ : v₁ ∈ F₁) (hv₂ : v₂ ∈ F₂)
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S)
    (hu_zero : ∀ i, ¬((Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i) → u i = 0)
    (hS_zero : ∀ i j,
      0 < (g i - (Gᵀ *ᵥ v₁) i) * (g j - (Gᵀ *ᵥ v₂) j) +
            (g i - (Gᵀ *ᵥ v₂) i) * (g j - (Gᵀ *ᵥ v₁) j) →
        S.toMatrix i j = 0)
    (hu_pos : ∀ i, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i → 0 < u i)
    (hS₁₁_pos : ∀ i j, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i < g i →
      (Gᵀ *ᵥ v₁) j = g j ∧ (Gᵀ *ᵥ v₂) j < g j → 0 < S.toMatrix i j)
    (hS₂₂_pos : ∀ i j, (Gᵀ *ᵥ v₁) i < g i ∧ (Gᵀ *ᵥ v₂) i = g i →
      (Gᵀ *ᵥ v₁) j < g j ∧ (Gᵀ *ᵥ v₂) j = g j → 0 < S.toMatrix i j) :
    ⊥ < rltOptVal Q c G g H h ∧ rltOptVal Q c G g H h < qpOptVal Q c G g H h := by
  have hv₁_qp : v₁ ∈ qpFeasible G g H h := hF₁.isFace.subset hv₁
  have hv₂_qp : v₂ ∈ qpFeasible G g H h := hF₂.isFace.subset hv₂
  let z₀ := ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂)
  have hz₀_rlt : z₀ ∈ rltFeasible G g H h := symmCross_mem_rltFeasible hv₁_qp hv₂_qp
  have hz₀_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) z₀ :=
    isMinOn_symmCross_rltFeasible_of_dual_support hv₁_qp hv₂_qp hd hu_zero hS_zero
  have hrlt_eq : rltOptVal Q c G g H h = (rltObj Q c z₀ : EReal) :=
    ((isMinOn_iff_rltObj_eq_rltOptVal hz₀_rlt).mp hz₀_min).symm
  have hgt_bot : ⊥ < rltOptVal Q c G g H h := by rw [hrlt_eq]; exact EReal.bot_lt_coe _
  refine ⟨hgt_bot, lt_of_le_of_ne (rltOptVal_le_qpOptVal Q c G g H h) fun hexact ↦ ?_⟩
  have hfin : qpOptVal Q c G g H h ≠ ⊤ ∧ qpOptVal Q c G g H h ≠ ⊥ := by
    rw [← hexact, hrlt_eq]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  obtain ⟨F₀, hF₀, v, hv, hv_min⟩ :=
    (rltOptVal_eq_qpOptVal_iff_exists_minimalFace_isMinOn ⟨v₁, hv₁_qp⟩ hfin).1.mp hexact
  have hv_qp : v ∈ qpFeasible G g H h := hF₀.isFace.subset hv
  obtain ⟨hu_nn, hS_nn, hc, hQ⟩ := isRLTDualFeasible_iff.mp hd
  have hv_rlt : (v, symmOuter v) ∈ rltFeasible G g H h := symmOuter_mem_rltFeasible hv_qp
  have hobj_eq : rltObj Q c (v, symmOuter v) = rltDualObj g h u w S := by
    have h1 := rltObj_sub_rltDualObj_eq hz₀_rlt hc hQ
    have h2 : rltDualObj g h u w S = rltObj Q c z₀ := by
      have hu_term : u ⬝ᵥ (g - Gᵀ *ᵥ ((1 / 2 : ℝ) • (v₁ + v₂))) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i
        · simp only [Pi.sub_apply, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply,
            Pi.add_apply, smul_eq_mul, hi.1, hi.2]
          ring
        · rw [hu_zero i hi, zero_mul]
      have hS_term :
          (∑ i : m, ∑ j : m, S.toMatrix i j *
            rltQuadMat G g ((1 / 2 : ℝ) • (v₁ + v₂)) (symmCross v₁ v₂) i j) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hnonneg :
            0 ≤ (g i - (Gᵀ *ᵥ v₁) i) * (g j - (Gᵀ *ᵥ v₂) j) +
                (g i - (Gᵀ *ᵥ v₂) i) * (g j - (Gᵀ *ᵥ v₁) j) :=
          add_nonneg
            (mul_nonneg (sub_nonneg.mpr (hv₁_qp.1 i)) (sub_nonneg.mpr (hv₂_qp.1 j)))
            (mul_nonneg (sub_nonneg.mpr (hv₂_qp.1 i)) (sub_nonneg.mpr (hv₁_qp.1 j)))
        rcases eq_or_lt_of_le hnonneg with h0 | hpos
        · rw [rltQuadMat_symmCross, Matrix.smul_apply, Matrix.add_apply,
            Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
          simp only [Pi.sub_apply]
          rw [h0.symm, smul_zero, mul_zero]
        · rw [hS_zero i j hpos, zero_mul]
      linarith
    have h3 : rltObj Q c (v, symmOuter v) = rltObj Q c z₀ :=
      le_antisymm (hv_min hz₀_rlt) (hz₀_min hv_rlt)
    linarith
  have hv_gap := rltObj_sub_rltDualObj_eq hv_rlt hc hQ
  rw [hobj_eq, sub_self] at hv_gap
  have hu_nn_v : 0 ≤ u ⬝ᵥ (g - Gᵀ *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_nn i) (sub_nonneg.mpr (hv_qp.1 i))
  have hS_nn_v : 0 ≤ ∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g v (symmOuter v) i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hS_nn i j) ((mem_rltFeasible_iff.mp hv_rlt).2.2.2 i j)
  have hu_cs : u ⬝ᵥ (g - Gᵀ *ᵥ v) = 0 := by linarith
  have hS_cs : (∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g v (symmOuter v) i j) = 0 := by
    linarith
  have hact_I₀ : ∀ i : m, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i → (Gᵀ *ᵥ v) i = g i := by
    intro i hi
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hu_nn j) (sub_nonneg.mpr (hv_qp.1 j))).mp hu_cs i (Finset.mem_univ i)
    have hsub0 : g i - (Gᵀ *ᵥ v) i = 0 := (mul_eq_zero.mp h0).resolve_left (hu_pos i hi).ne'
    linarith
  have hact_I₁ : ∀ i : m, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i < g i → (Gᵀ *ᵥ v) i = g i := by
    intro i hi
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hS_nn a b) ((mem_rltFeasible_iff.mp hv_rlt).2.2.2 a b)).mp hS_cs i
      (Finset.mem_univ i)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hS_nn i b) ((mem_rltFeasible_iff.mp hv_rlt).2.2.2 i b)).mp hrow i
      (Finset.mem_univ i)
    have hq0 : rltQuadMat G g v (symmOuter v) i i = 0 :=
      (mul_eq_zero.mp h0).resolve_left (hS₁₁_pos i i hi hi).ne'
    rw [rltQuadMat_symmOuter, Matrix.vecMulVec_apply, Pi.sub_apply] at hq0
    have hsub0 : g i - (Gᵀ *ᵥ v) i = 0 := mul_self_eq_zero.mp hq0
    linarith
  have hact_I₂ : ∀ i : m, (Gᵀ *ᵥ v₁) i < g i ∧ (Gᵀ *ᵥ v₂) i = g i → (Gᵀ *ᵥ v) i = g i := by
    intro i hi
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hS_nn a b) ((mem_rltFeasible_iff.mp hv_rlt).2.2.2 a b)).mp hS_cs i
      (Finset.mem_univ i)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hS_nn i b) ((mem_rltFeasible_iff.mp hv_rlt).2.2.2 i b)).mp hrow i
      (Finset.mem_univ i)
    have hq0 : rltQuadMat G g v (symmOuter v) i i = 0 :=
      (mul_eq_zero.mp h0).resolve_left (hS₂₂_pos i i hi hi).ne'
    rw [rltQuadMat_symmOuter, Matrix.vecMulVec_apply, Pi.sub_apply] at hq0
    have hsub0 : g i - (Gᵀ *ᵥ v) i = 0 := mul_self_eq_zero.mp hq0
    linarith
  have hv_mem_F₁ : v ∈ F₁ := by
    refine activeFace_subset_of_mem_isFace hF₁.isFace hv₁ ⟨hv_qp, fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le (hv₂_qp.1 i) with hi₂ | hi₂
    · exact hact_I₁ i ⟨mem_activeIneq_iff.mp hi, hi₂⟩
    · exact hact_I₀ i ⟨mem_activeIneq_iff.mp hi, hi₂⟩
  have hv_mem_F₂ : v ∈ F₂ := by
    refine activeFace_subset_of_mem_isFace hF₂.isFace hv₂ ⟨hv_qp, fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le (hv₁_qp.1 i) with hi₁ | hi₁
    · exact hact_I₂ i ⟨hi₁, mem_activeIneq_iff.mp hi⟩
    · exact hact_I₀ i ⟨hi₁, mem_activeIneq_iff.mp hi⟩
  exact Set.disjoint_left.mp (disjoint_of_isMinimalFace_ne hF₁ hF₂ hne_F) hv_mem_F₁ hv_mem_F₂

/-- **Lemma 6.1 (existential objective synthesis)**: given any two distinct minimal faces
`F₁ ≠ F₂` of `qpFeasible G g H h`, there exists `(Q, c)` with `⊥ < rltOptVal < qpOptVal`. -/
theorem exists_inexact_rlt_obj_of_two_minimalFaces
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {F₁ F₂ : Set (n → ℝ)}
    (hF₁ : IsMinimalFace (qpFeasible G g H h) F₁)
    (hF₂ : IsMinimalFace (qpFeasible G g H h) F₂)
    (hne_F : F₁ ≠ F₂) :
    ∃ (Q : Matrix.SymmFrobenius n) (c : n → ℝ),
      ⊥ < rltOptVal Q c G g H h ∧ rltOptVal Q c G g H h < qpOptVal Q c G g H h := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite p
  obtain ⟨v₁, hv₁⟩ := hF₁.isFace.nonempty
  obtain ⟨v₂, hv₂⟩ := hF₂.isFace.nonempty
  let u := twoPointDualU G g v₁ v₂
  let S := twoPointDualS G g v₁ v₂
  have hQsymm : (G * S.toMatrix * Gᵀ).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [S.toMatrix_apply_comm j i]; ring
  let Q : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.ofIsSymm (G * S.toMatrix * Gᵀ) hQsymm
  let c : n → ℝ := -G *ᵥ u - G *ᵥ (S.toMatrix *ᵥ g)
  obtain ⟨hu_nn, hS_nn, hu_z, hS_z, hu_p, _, _, _, hS11, hS22⟩ :=
    twoPointDual_props G g v₁ v₂
  have hd : IsRLTDualFeasible Q c G g H h u 0 0 S :=
    ⟨hu_nn, hS_nn, by simp [c], by simp [Q]⟩
  refine ⟨Q, c, inexact_rlt_of_two_minimalFaces hF₁ hF₂ hne_F hv₁ hv₂ hd hu_z
    (fun i j hij ↦ hS_z i j ?_) hu_p hS11 hS22⟩
  have hr₁i : 0 ≤ g i - (Gᵀ *ᵥ v₁) i := sub_nonneg.mpr ((hF₁.isFace.subset hv₁).1 i)
  have hr₁j : 0 ≤ g j - (Gᵀ *ᵥ v₁) j := sub_nonneg.mpr ((hF₁.isFace.subset hv₁).1 j)
  have hr₂i : 0 ≤ g i - (Gᵀ *ᵥ v₂) i := sub_nonneg.mpr ((hF₂.isFace.subset hv₂).1 i)
  have hr₂j : 0 ≤ g j - (Gᵀ *ᵥ v₂) j := sub_nonneg.mpr ((hF₂.isFace.subset hv₂).1 j)
  by_contra hnot; push Not at hnot
  have ht1 : (g i - (Gᵀ *ᵥ v₁) i) * (g j - (Gᵀ *ᵥ v₂) j) = 0 := by
    rcases lt_or_eq_of_le ((hF₁.isFace.subset hv₁).1 i) with hi | hi
    · rw [le_antisymm (sub_nonpos.mpr (hnot.1 hi)) hr₂j, mul_zero]
    · rw [hi, sub_self, zero_mul]
  have ht2 : (g i - (Gᵀ *ᵥ v₂) i) * (g j - (Gᵀ *ᵥ v₁) j) = 0 := by
    rcases lt_or_eq_of_le ((hF₂.isFace.subset hv₂).1 i) with hi | hi
    · rw [le_antisymm (sub_nonpos.mpr (hnot.2 hi)) hr₁j, mul_zero]
    · rw [hi, sub_self, zero_mul]
  linarith

/-- **Example 6.1**: on `Fin 2`, for the strip
`F = {x | x 0 + x 1 ≤ 1 ∧ -(x 0 + x 1) ≤ 1}` (which has no vertices and two parallel minimal
faces `{x | x 0 + x 1 = 1}` and `{x | x 0 + x 1 = -1}`), choosing `Q = [[3, 3], [3, 3]]` and
`c = ![1, 1]` yields `rltOptVal = -3 / 2` and `qpOptVal = -1 / 6` (attained at
`x* = ![-(1 / 6), -(1 / 6)]`), so `⊥ < rltOptVal < qpOptVal`. -/
theorem example_min_face_rlt_inexact :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
      (H : Matrix (Fin 2) Empty ℝ) (h : Empty → ℝ)
      (Q : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ),
      qpFeasible G g H h = {x : Fin 2 → ℝ | x 0 + x 1 ≤ 1 ∧ -(x 0 + x 1) ≤ 1} ∧
      Set.extremePoints ℝ (qpFeasible G g H h) = ∅ ∧
      rltOptVal Q c G g H h = ((-3 / 2 : ℝ) : EReal) ∧
      qpOptVal Q c G g H h = ((-1 / 6 : ℝ) : EReal) ∧
      IsMinOn (qpObj Q c) (qpFeasible G g H h) ![-(1 / 6 : ℝ), -(1 / 6 : ℝ)] ∧
      ⊥ < rltOptVal Q c G g H h ∧ rltOptVal Q c G g H h < qpOptVal Q c G g H h := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ i ↦ if i = 0 then 1 else -1
  let g : Fin 2 → ℝ := fun _ ↦ 1
  let H : Matrix (Fin 2) Empty ℝ := 0
  let h : Empty → ℝ := 0
  let Q : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ ↦ (3 : ℝ)) (by ext _ _; rfl)
  let c : Fin 2 → ℝ := fun _ ↦ 1
  have hF_eq : qpFeasible G g H h = {x : Fin 2 → ℝ | x 0 + x 1 ≤ 1 ∧ -(x 0 + x 1) ≤ 1} := by
    ext x; rw [mem_qpFeasible_iff]
    have hH : Hᵀ *ᵥ x = h := funext fun k ↦ k.elim
    simp only [hH, and_true, Pi.le_def, G, g, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply]
    constructor
    · intro hall
      have h0 := hall 0; have h1 := hall 1
      simp only [↓reduceIte, one_ne_zero] at h0 h1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩ i; fin_cases i <;> simp <;> linarith
  have hno_ext : Set.extremePoints ℝ (qpFeasible G g H h) = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
    have hpert := ((mem_extremePoints_qpFeasible_iff_sub_add_mem hx.1).mp hx ![1, -1]).1
    have hsub : x - ![1, -1] ∈ qpFeasible G g H h := by
      rw [hF_eq] at hx ⊢; obtain ⟨h1, h2⟩ := hx.1
      simp only [Set.mem_ofPred_eq, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩
    have hadd : x + ![1, -1] ∈ qpFeasible G g H h := by
      rw [hF_eq] at hx ⊢; obtain ⟨h1, h2⟩ := hx.1
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩
    have h0 := congrFun (hpert ⟨hsub, hadd⟩) 0; norm_num at h0
  let v₁ : Fin 2 → ℝ := ![1, 0]
  let v₂ : Fin 2 → ℝ := ![0, -1]
  have hv₁ : v₁ ∈ qpFeasible G g H h := by rw [hF_eq]; simp [v₁]
  have hv₂ : v₂ ∈ qpFeasible G g H h := by rw [hF_eq]; simp [v₂]
  let S : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm
      (Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℝ) else 2) else 0)
      (by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; split_ifs <;> simp_all)
  have hQ_mat : Q.toMatrix = Matrix.of fun _ _ ↦ (3 : ℝ) := rfl
  have hS_mat : S.toMatrix = Matrix.of fun i j ↦
      if i = j then (if i = 0 then (1 : ℝ) else 2) else 0 := rfl
  have hd : IsRLTDualFeasible Q c G g H h 0 0 0 S := by
    refine ⟨fun _ ↦ le_rfl, fun i j ↦ ?_, ?_, ?_⟩
    · simp only [hS_mat, Matrix.of_apply]; split_ifs <;> norm_num
    · ext a; dsimp only [G, g, c]; fin_cases a <;>
        simp [hS_mat, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
    · ext a b; dsimp only [G]; fin_cases a <;> fin_cases b <;>
        simp [hQ_mat, hS_mat, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
  let z₀ := ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂)
  have hz₀_rlt : z₀ ∈ rltFeasible G g H h := symmCross_mem_rltFeasible hv₁ hv₂
  have hz₀_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) z₀ := by
    refine isMinOn_symmCross_rltFeasible_of_dual_support hv₁ hv₂ hd (fun _ _ ↦ rfl)
      fun i j hij ↦ ?_
    dsimp only [G, g, v₁, v₂] at hij ⊢
    fin_cases i <;> fin_cases j <;>
      simp [hS_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hij ⊢
  have hrlt_val : rltOptVal Q c G g H h = ((-3 / 2 : ℝ) : EReal) := by
    have h1 := ((isMinOn_iff_rltObj_eq_rltOptVal hz₀_rlt).mp hz₀_min).symm
    have hobj : rltObj Q c z₀ = -3 / 2 := by
      dsimp only [z₀, c, v₁, v₂]
      simp [rltObj_def, Matrix.SymmFrobenius.inner_eq_sum, hQ_mat,
        Fin.sum_univ_two, dotProduct]
      norm_num
    rw [h1, hobj]
  let x_star : Fin 2 → ℝ := ![-(1 / 6 : ℝ), -(1 / 6 : ℝ)]
  have hx_star_mem : x_star ∈ qpFeasible G g H h := by
    rw [hF_eq]; simp [x_star]; norm_num
  have hx_star_obj : qpObj Q c x_star = -1 / 6 := by
    dsimp only [c, x_star]
    simp [qpObj_def, hQ_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hqp_min : IsMinOn (qpObj Q c) (qpFeasible G g H h) x_star := by
    intro x _
    change qpObj Q c x_star ≤ qpObj Q c x
    rw [hx_star_obj]
    have hquad : qpObj Q c x = (3 / 2 : ℝ) * (x 0 + x 1 + 1 / 3) ^ 2 - 1 / 6 := by
      dsimp only [c]
      simp [qpObj_def, hQ_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hsq := sq_nonneg (x 0 + x 1 + 1 / 3)
    linarith
  have hqp_val : qpOptVal Q c G g H h = ((-1 / 6 : ℝ) : EReal) := by
    rw [← (isMinOn_iff_qpObj_eq_qpOptVal hx_star_mem).mp hqp_min, hx_star_obj]
  refine ⟨G, g, H, h, Q, c, hF_eq, hno_ext, hrlt_val, hqp_val, hqp_min, ?_, ?_⟩
  · rw [hrlt_val]; exact EReal.bot_lt_coe (-3 / 2 : ℝ)
  · rw [hrlt_val, hqp_val, EReal.coe_lt_coe_iff]; norm_num

end InexactConstructions

/-! ### Subsection 6.4: Implications of a unique minimal face or unique vertex -/

section UniqueMinimalFace

/-- **Lemma 6.2**: if `qpFeasible G g H h` has a unique minimal face
`F₀`, then its `(RLT)` relaxation is either exact (`rltOptVal = qpOptVal`) or unbounded below
(`rltOptVal = ⊥`). -/
theorem rltOptVal_eq_qpOptVal_or_eq_bot_of_unique_minimalFace
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (huniq : ∃! F₀, IsMinimalFace (qpFeasible G g H h) F₀) :
    rltOptVal Q c G g H h = qpOptVal Q c G g H h ∨ rltOptVal Q c G g H h = ⊥ := by
  classical
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite p
  obtain ⟨F₀, hF₀, hF₀_uniq⟩ := huniq
  obtain ⟨v, hv⟩ := hF₀.isFace.nonempty
  have hv_qp : v ∈ qpFeasible G g H h := hF₀.isFace.subset hv
  by_cases hbot : rltOptVal Q c G g H h = ⊥
  · exact Or.inr hbot
  · refine Or.inl ?_
    let m₀ := {i : m // (Gᵀ *ᵥ v) i = g i}
    let G0 : Matrix n m₀ ℝ := Matrix.of fun a i ↦ G a i.1
    let g0 : m₀ → ℝ := fun i ↦ g i.1
    have hv₀ : v ∈ qpFeasible G0 g0 H h :=
      ⟨fun i ↦ (i.2).le, hv_qp.2⟩
    have hstrict_all : ∀ j : m, (Gᵀ *ᵥ v) j < g j →
        ∀ y ∈ qpFeasible G g H h, (Gᵀ *ᵥ y) j < g j := by
      intro j hj y hy
      obtain ⟨_, _, w, _, _, hmin_w, _, hw_mem, hdecomp⟩ :=
        exists_minimalFace_reps_qpFeasible_decomp ⟨v, hv_qp⟩
      rw [hdecomp] at hy
      obtain ⟨u, hu, r, hr, rfl⟩ := hy
      have hu_F₀ : u ∈ F₀ := by
        have hsub : convexHull ℝ (Set.range w) ⊆ F₀ := by
          refine convexHull_min ?_ hF₀.isFace.convex
          rintro _ ⟨i, rfl⟩
          rw [← hF₀_uniq _ (hmin_w i)]
          exact hw_mem i
        exact hsub hu
      have hker := minimalFace_eq_vadd_ker hF₀ hv
      have hu_ker : Gᵀ *ᵥ (u - v) = 0 ∧ Hᵀ *ᵥ (u - v) = 0 := by rwa [hker] at hu_F₀
      have hGu : (Gᵀ *ᵥ u) j = (Gᵀ *ᵥ v) j := by
        have h1 := congrFun hu_ker.1 j
        rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply] at h1; linarith
      rw [Matrix.mulVec_add, Pi.add_apply, hGu]
      have hrG : (Gᵀ *ᵥ r) j ≤ 0 := (mem_qpRecession_iff.mp hr).1 j
      linarith
    have hfeas_eq : qpFeasible G0 g0 H h = qpFeasible G g H h := by
      refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ⟨fun i ↦ hy.1 i.1, hy.2⟩)
      by_contra hnot
      have hex_viol : ∃ j : m, g j < (Gᵀ *ᵥ y) j := by
        by_contra hall; push Not at hall
        exact hnot ⟨hall, hy.2⟩
      obtain ⟨j₀, hj₀⟩ := hex_viol
      let I_viol : Finset m := Finset.univ.filter fun j : m ↦ g j < (Gᵀ *ᵥ y) j
      have hI_ne : I_viol.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
      let ratio (j : m) : ℝ := (g j - (Gᵀ *ᵥ v) j) / ((Gᵀ *ᵥ y) j - (Gᵀ *ᵥ v) j)
      obtain ⟨j_min, hj_min_I, hj_min_le⟩ := I_viol.exists_min_image ratio hI_ne
      have hj_min_gt : g j_min < (Gᵀ *ᵥ y) j_min := (Finset.mem_filter.mp hj_min_I).2
      have hv_lt : (Gᵀ *ᵥ v) j_min < g j_min :=
        lt_of_le_of_ne (hv_qp.1 j_min) (fun heq ↦ hj_min_gt.not_ge (hy.1 ⟨j_min, heq⟩))
      have hden_pos : 0 < (Gᵀ *ᵥ y) j_min - (Gᵀ *ᵥ v) j_min := by linarith
      let t : ℝ := ratio j_min
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hv_lt) hden_pos
      have ht_lt_one : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
      let z_t : n → ℝ := (1 - t) • v + t • y
      have hz_t_mem : z_t ∈ qpFeasible G g H h := by
        refine ⟨fun j ↦ ?_, ?_⟩
        · simp only [z_t, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          by_cases hj : j ∈ I_viol
          · have hj_gt : g j < (Gᵀ *ᵥ y) j := (Finset.mem_filter.mp hj).2
            have hvj_lt : (Gᵀ *ᵥ v) j < g j :=
              lt_of_le_of_ne (hv_qp.1 j) (fun heq ↦ hj_gt.not_ge (hy.1 ⟨j, heq⟩))
            have hd_pos : 0 < (Gᵀ *ᵥ y) j - (Gᵀ *ᵥ v) j := by linarith
            have ht_le : t ≤ ratio j := hj_min_le j hj
            have hmul : t * ((Gᵀ *ᵥ y) j - (Gᵀ *ᵥ v) j) ≤ g j - (Gᵀ *ᵥ v) j :=
              (le_div_iff₀ hd_pos).mp ht_le
            linarith
          · have hj_le : (Gᵀ *ᵥ y) j ≤ g j := not_lt.mp (fun hgt ↦
              hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩))
            have h1 : (1 - t) * (Gᵀ *ᵥ v) j ≤ (1 - t) * g j :=
              mul_le_mul_of_nonneg_left (hv_qp.1 j) (by linarith)
            have h2 : t * (Gᵀ *ᵥ y) j ≤ t * g j :=
              mul_le_mul_of_nonneg_left hj_le ht_pos.le
            linarith
        · simp only [z_t, Matrix.mulVec_add, Matrix.mulVec_smul, hv_qp.2, hy.2]
          ext k; simp; ring
      have hz_t_eq : (Gᵀ *ᵥ z_t) j_min = g j_min := by
        simp only [z_t, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, t, ratio]
        have h1 : ((g j_min - (Gᵀ *ᵥ v) j_min) / ((Gᵀ *ᵥ y) j_min - (Gᵀ *ᵥ v) j_min)) *
            ((Gᵀ *ᵥ y) j_min - (Gᵀ *ᵥ v) j_min) = g j_min - (Gᵀ *ᵥ v) j_min :=
          div_mul_cancel₀ _ hden_pos.ne'
        linarith
      exact (hstrict_all j_min hv_lt z_t hz_t_mem).ne hz_t_eq
    let A_farkas : Matrix n (m₀ ⊕ (p ⊕ p)) ℝ :=
      Matrix.fromCols G0 (Matrix.fromCols H (-H))
    let b_farkas : m₀ ⊕ (p ⊕ p) → ℝ := Sum.elim g0 (Sum.elim h (-h))
    have hA_iff (y : n → ℝ) : A_farkasᵀ *ᵥ y ≤ b_farkas ↔ y ∈ qpFeasible G0 g0 H h := by
      simp only [A_farkas, b_farkas, Pi.le_def, Sum.forall, Matrix.transpose_fromCols,
        Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, Matrix.transpose_neg,
        Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff, mem_qpFeasible_iff]
      refine ⟨fun ⟨hG, hH1, hH2⟩ ↦ ⟨hG, funext fun k ↦ le_antisymm (hH1 k) (hH2 k)⟩,
        fun ⟨hG, hH⟩ ↦ ⟨hG, fun k ↦ (congrFun hH k).le, fun k ↦ (congrFun hH k).ge⟩⟩
    have hFarkas (j : m) :
        ∃ (lam : m₀ → ℝ) (mu : p → ℝ) (delta : ℝ),
          (∀ a, 0 ≤ lam a) ∧ 0 ≤ delta ∧
          (∀ r : n, G r j = (G0 *ᵥ lam + H *ᵥ mu) r) ∧
          g j = g0 ⬝ᵥ lam + h ⬝ᵥ mu + delta := by
      have hfeas_A : ∃ y, A_farkasᵀ *ᵥ y ≤ b_farkas := ⟨v, (hA_iff v).mpr hv₀⟩
      have hvalid_A : ∀ y, A_farkasᵀ *ᵥ y ≤ b_farkas → (fun r ↦ G r j) ⬝ᵥ y ≤ g j := by
        intro y hy
        have hy_qp : y ∈ qpFeasible G g H h := hfeas_eq ▸ (hA_iff y).mp hy
        have hdot : (fun r ↦ G r j) ⬝ᵥ y = (Gᵀ *ᵥ y) j := by simp [dotProduct, Matrix.mulVec]
        rw [hdot]; exact hy_qp.1 j
      obtain ⟨ξ, hξ_nn, hAξ, hξ_le⟩ :=
        (A_farkasᵀ.farkas_affine hfeas_A (fun r ↦ G r j) (g j)).mp hvalid_A
      rw [Matrix.transpose_transpose] at hAξ
      let lam : m₀ → ℝ := fun a ↦ ξ (Sum.inl a)
      let mu : p → ℝ := fun k ↦ ξ (Sum.inr (Sum.inl k)) - ξ (Sum.inr (Sum.inr k))
      let delta : ℝ := g j - (g0 ⬝ᵥ lam + h ⬝ᵥ mu)
      have hAξ_r : ∀ r : n, G r j = (G0 *ᵥ lam + H *ᵥ mu) r := by
        intro r
        have hr := congrFun hAξ r
        simp only [A_farkas, Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.neg_apply, neg_mul,
          Finset.sum_neg_distrib, lam, mu] at hr ⊢
        rw [← hr]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
      have hdelta_nn : 0 ≤ delta := by
        simp only [b_farkas, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hξ_le
        have hmu_dot : h ⬝ᵥ mu = (∑ k : p, ξ (Sum.inr (Sum.inl k)) * h k) -
            ∑ k : p, ξ (Sum.inr (Sum.inr k)) * h k := by
          simp only [dotProduct, mu, mul_sub, Finset.sum_sub_distrib]
          refine congrArg₂ (· - ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        dsimp only [delta, lam, dotProduct] at hmu_dot ⊢
        have hcomm : (∑ a : m₀, g0 a * ξ (Sum.inl a)) = ∑ a : m₀, ξ (Sum.inl a) * g0 a :=
          Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        linarith
      refine ⟨lam, mu, delta, fun a ↦ hξ_nn _, hdelta_nn, hAξ_r, ?_⟩
      dsimp only [delta]; ring
    choose lam mu delta hlam_nn hdelta_nn hG_rep hg_rep using hFarkas
    let Λ : Matrix m₀ m ℝ := Matrix.of fun a j ↦ lam j a
    let M : Matrix p m ℝ := Matrix.of fun c j ↦ mu j c
    have hG_mat : G = G0 * Λ + H * M := by
      ext r j
      simp [Λ, M, Matrix.mul_apply, Matrix.mulVec, dotProduct, hG_rep j r]
    have hg_vec : g = Λᵀ *ᵥ g0 + Mᵀ *ᵥ h + delta := by
      ext j
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Λ, M, hg_rep j]
      have s1 : (∑ a : m₀, lam j a * g0 a) = ∑ a : m₀, g0 a * lam j a :=
        Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      have s2 : (∑ c : p, mu j c * h c) = ∑ c : p, h c * mu j c :=
        Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      linarith
    have hrlt_eq_sub : rltFeasible G0 g0 H h = rltFeasible G g H h := by
      refine Set.Subset.antisymm ?_ fun ⟨x, X⟩ hz ↦ ?_
      · rintro ⟨x, X⟩ hz
        obtain ⟨hG0x, hHx, hHX, hQ0⟩ := mem_rltFeasible_iff.mp hz
        have hx_mem : x ∈ qpFeasible G g H h := hfeas_eq ▸ ⟨hG0x, hHx⟩
        refine mem_rltFeasible_iff.mpr ⟨hx_mem.1, hHx, hHX, fun i j ↦ ?_⟩
        have hGx : Gᵀ *ᵥ x = Λᵀ *ᵥ (G0ᵀ *ᵥ x) + Mᵀ *ᵥ h := by
          calc Gᵀ *ᵥ x
            _ = (G0 * Λ + H * M)ᵀ *ᵥ x := by congr 1; exact congrArg Matrix.transpose hG_mat
            _ = Λᵀ *ᵥ (G0ᵀ *ᵥ x) + Mᵀ *ᵥ h := by
                rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
                  Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHx]
        have hXH : X.toMatrix * H = Matrix.vecMulVec x h := by
          have htr := congrArg Matrix.transpose hHX
          rw [Matrix.transpose_mul, X.transpose_toMatrix, Matrix.transpose_transpose] at htr
          rw [htr]; ext r c; simp [Matrix.vecMulVec_apply, mul_comm]
        have hMH_XH : Mᵀ * Hᵀ * X.toMatrix * (G0 * Λ) =
            Matrix.vecMulVec (Mᵀ *ᵥ h) (Λᵀ *ᵥ (G0ᵀ *ᵥ x)) := by
          have hH_xG0 : Hᵀ * (X.toMatrix * G0) = Matrix.vecMulVec h (G0ᵀ *ᵥ x) := by
            have h1 : (Hᵀ * X.toMatrix) * G0 = Matrix.vecMulVec h x * G0 := by rw [hHX]
            rw [Matrix.mul_assoc] at h1; rw [h1]; ext c d
            simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
              Matrix.transpose_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
          calc Mᵀ * Hᵀ * X.toMatrix * (G0 * Λ)
            _ = Mᵀ * (Hᵀ * (X.toMatrix * G0)) * Λ := by simp only [Matrix.mul_assoc]
            _ = Mᵀ * Matrix.vecMulVec h (G0ᵀ *ᵥ x) * Λ := by rw [hH_xG0]
            _ = Matrix.vecMulVec (Mᵀ *ᵥ h) (Λᵀ *ᵥ (G0ᵀ *ᵥ x)) := by
                ext a b
                set y : m₀ → ℝ := G0ᵀ *ᵥ x
                calc (Mᵀ * Matrix.vecMulVec h y * Λ) a b
                  _ = ∑ d : m₀, ∑ c : p, M c a * (h c * y d) * Λ d b := by
                      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply,
                        Matrix.transpose_apply, Finset.sum_mul]
                  _ = ∑ c : p, ∑ d : m₀, M c a * (h c * y d) * Λ d b :=
                      Finset.sum_comm
                  _ = Matrix.vecMulVec (Mᵀ *ᵥ h) (Λᵀ *ᵥ y) a b := by
                      rw [Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.mulVec, dotProduct,
                        dotProduct, Finset.sum_mul_sum]
                      simp only [Matrix.transpose_apply]
                      exact Finset.sum_congr rfl fun c _ ↦
                        Finset.sum_congr rfl fun d _ ↦ by ring
        have hG0_XH : Λᵀ * G0ᵀ * X.toMatrix * (H * M) =
            Matrix.vecMulVec (Λᵀ *ᵥ (G0ᵀ *ᵥ x)) (Mᵀ *ᵥ h) := by
          have htr := congrArg Matrix.transpose hMH_XH
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_mul, X.transpose_toMatrix, Matrix.transpose_transpose,
            Matrix.transpose_transpose, Matrix.transpose_vecMulVec] at htr
          simpa only [Matrix.mul_assoc] using htr
        have hMH_HM : Mᵀ * Hᵀ * X.toMatrix * (H * M) =
            Matrix.vecMulVec (Mᵀ *ᵥ h) (Mᵀ *ᵥ h) := by
          have hH_xh : Hᵀ * (X.toMatrix * H) = Matrix.vecMulVec h h := by
            rw [hXH]; ext c d
            simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
              ← mul_assoc, ← Finset.sum_mul]
            congr 1; simpa [Matrix.mulVec, dotProduct] using congrFun hHx c
          calc Mᵀ * Hᵀ * X.toMatrix * (H * M)
            _ = Mᵀ * (Hᵀ * (X.toMatrix * H)) * M := by simp only [Matrix.mul_assoc]
            _ = Mᵀ * Matrix.vecMulVec h h * M := by rw [hH_xh]
            _ = Matrix.vecMulVec (Mᵀ *ᵥ h) (Mᵀ *ᵥ h) := by
                ext a b
                simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
                  Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
        have hGXG : Gᵀ * X.toMatrix * G =
            Λᵀ * (G0ᵀ * X.toMatrix * G0) * Λ +
              Matrix.vecMulVec (Mᵀ *ᵥ h) (Λᵀ *ᵥ (G0ᵀ *ᵥ x)) +
              Matrix.vecMulVec (Λᵀ *ᵥ (G0ᵀ *ᵥ x)) (Mᵀ *ᵥ h) +
              Matrix.vecMulVec (Mᵀ *ᵥ h) (Mᵀ *ᵥ h) := by
          calc Gᵀ * X.toMatrix * G
            _ = (Λᵀ * G0ᵀ + Mᵀ * Hᵀ) * X.toMatrix * (G0 * Λ + H * M) := by
                conv_lhs => rw [hG_mat]
                rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul]
            _ = Λᵀ * G0ᵀ * X.toMatrix * (G0 * Λ) + Mᵀ * Hᵀ * X.toMatrix * (G0 * Λ) +
                  (Λᵀ * G0ᵀ * X.toMatrix * (H * M) + Mᵀ * Hᵀ * X.toMatrix * (H * M)) := by
                simp only [Matrix.mul_add, Matrix.add_mul]
            _ = Λᵀ * (G0ᵀ * X.toMatrix * G0) * Λ +
                  Matrix.vecMulVec (Mᵀ *ᵥ h) (Λᵀ *ᵥ (G0ᵀ *ᵥ x)) +
                  Matrix.vecMulVec (Λᵀ *ᵥ (G0ᵀ *ᵥ x)) (Mᵀ *ᵥ h) +
                  Matrix.vecMulVec (Mᵀ *ᵥ h) (Mᵀ *ᵥ h) := by
                rw [hMH_XH, hG0_XH, hMH_HM]; simp only [Matrix.mul_assoc]; abel
        have hquad_entry : rltQuadMat G g x X i j =
            delta i * delta j +
            delta i * (Λᵀ *ᵥ (g0 - G0ᵀ *ᵥ x)) j +
            (Λᵀ *ᵥ (g0 - G0ᵀ *ᵥ x)) i * delta j +
            (Λᵀ * rltQuadMat G0 g0 x X * Λ) i j := by
          have hlin₁ : (Λᵀ *ᵥ g0) i * (Λᵀ *ᵥ (G0ᵀ *ᵥ x)) j =
              ∑ a : m₀, ∑ b : m₀, Λ a i * g0 a * ((G0ᵀ *ᵥ x) b * Λ b j) := by
            rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
            simp only [Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          have hlin₂ : (Λᵀ *ᵥ (G0ᵀ *ᵥ x)) i * (Λᵀ *ᵥ g0) j =
              ∑ a : m₀, ∑ b : m₀, Λ a i * (G0ᵀ *ᵥ x) a * (g0 b * Λ b j) := by
            rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
            simp only [Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          have hlin₃ : (Λᵀ *ᵥ g0) i * (Λᵀ *ᵥ g0) j =
              ∑ a : m₀, ∑ b : m₀, Λ a i * g0 a * (Λ b j * g0 b) := by
            rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
            simp only [Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
          have hrhs_quad : (Λᵀ * rltQuadMat G0 g0 x X * Λ) i j =
              ∑ a : m₀, ∑ b : m₀, Λ a i * rltQuadMat G0 g0 x X a b * Λ b j := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
          have hsum_quad :
              (Λᵀ * (G0ᵀ * X.toMatrix * G0) * Λ) i j -
                (∑ a : m₀, ∑ b : m₀, Λ a i * (G0ᵀ *ᵥ x) a * (g0 b * Λ b j)) -
                (∑ a : m₀, ∑ b : m₀, Λ a i * g0 a * ((G0ᵀ *ᵥ x) b * Λ b j)) +
                (∑ a : m₀, ∑ b : m₀, Λ a i * g0 a * (Λ b j * g0 b)) =
              (Λᵀ * rltQuadMat G0 g0 x X * Λ) i j := by
            rw [hrhs_quad]
            have h1 : (Λᵀ * (G0ᵀ * X.toMatrix * G0) * Λ) i j =
                ∑ a : m₀, ∑ b : m₀, Λ a i * (G0ᵀ * X.toMatrix * G0) a b * Λ b j := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
              rw [Finset.sum_comm]
            rw [h1]
            simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [rltQuadMat_apply]; ring
          rw [rltQuadMat_apply, hGXG, hGx]
          simp only [hg_vec, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply,
            Matrix.mulVec_sub, Pi.sub_apply, mul_sub, sub_mul, mul_add, add_mul]
          rw [hlin₁, hlin₂, hlin₃]
          linarith [hsum_quad]
        rw [hquad_entry]
        have t1 : 0 ≤ delta i * delta j := mul_nonneg (hdelta_nn i) (hdelta_nn j)
        have t2 : 0 ≤ delta i * (Λᵀ *ᵥ (g0 - G0ᵀ *ᵥ x)) j := by
          refine mul_nonneg (hdelta_nn i) (Finset.sum_nonneg fun a _ ↦ ?_)
          exact mul_nonneg (hlam_nn j a) (sub_nonneg.mpr (hG0x a))
        have t3 : 0 ≤ (Λᵀ *ᵥ (g0 - G0ᵀ *ᵥ x)) i * delta j := by
          refine mul_nonneg (Finset.sum_nonneg fun a _ ↦ ?_) (hdelta_nn j)
          exact mul_nonneg (hlam_nn i a) (sub_nonneg.mpr (hG0x a))
        have t4 : 0 ≤ (Λᵀ * rltQuadMat G0 g0 x X * Λ) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          refine Finset.sum_nonneg fun b _ ↦ mul_nonneg ?_ (hlam_nn j b)
          exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hlam_nn i a) (hQ0 a b)
        linarith
      · obtain ⟨hGx, hHx, hHX, hQ⟩ := mem_rltFeasible_iff.mp hz
        exact mem_rltFeasible_iff.mpr ⟨fun i ↦ hGx i.1, hHx, hHX, fun i j ↦ hQ i.1 j.1⟩
    have hrlt_val_eq : rltOptVal Q c G0 g0 H h = rltOptVal Q c G g H h := by
      rw [rltOptVal_def, rltOptVal_def, hrlt_eq_sub]
    have hrlt_fin : ∃ μ : ℝ, rltOptVal Q c G0 g0 H h = (μ : EReal) := by
      cases hval : rltOptVal Q c G0 g0 H h with
      | bot => exact absurd (hrlt_val_eq.symm.trans hval) hbot
      | coe μ => exact ⟨μ, rfl⟩
      | top =>
        exact absurd (hval ▸ rltOptVal_le_of_mem (symmOuter_mem_rltFeasible hv₀))
          (EReal.coe_lt_top _).not_ge
    obtain ⟨μ, hμ⟩ := hrlt_fin
    obtain ⟨u0, w, R, S0, hd0, _⟩ := exists_isRLTDualFeasible_le_of_forall_le ⟨v, hv₀⟩
      (fun z hz ↦ EReal.coe_le_coe_iff.mp (hμ ▸ rltOptVal_le_of_mem hz))
    have hv_min0 : IsMinOn (rltObj Q c) (rltFeasible G0 g0 H h) (v, symmOuter v) :=
      (isMinOn_symmOuter_rltFeasible_iff_of_mem hv₀).mpr
        ⟨u0, w, R, S0, hd0, fun i hi ↦ absurd i.2 hi.ne, fun i _ hi _ ↦ absurd i.2 hi.ne⟩
    have hv_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) (v, symmOuter v) := by
      rwa [← hrlt_eq_sub]
    have hrlt_eq_v : rltOptVal Q c G g H h = (qpObj Q c v : EReal) := by
      rw [← (isMinOn_iff_rltObj_eq_rltOptVal (symmOuter_mem_rltFeasible hv_qp)).mp hv_min,
        rltObj_symmOuter]
    refine le_antisymm (rltOptVal_le_qpOptVal Q c G g H h) ?_
    rw [hrlt_eq_v]; exact qpOptVal_le_of_mem hv_qp

private def polyhedronCoordMatrix {E ι : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (e : E ≃ₗ[ℝ] (Fin d → ℝ)) (f : ι → Module.Dual ℝ E) : Matrix (Fin d) ι ℝ :=
  Matrix.of fun k i ↦ -f i (e.symm (Pi.single k 1))

private def emptyConstraintMatrix (n : Type*) : Matrix n Empty ℝ := Matrix.of fun _ k ↦ k.elim

private lemma polyhedronCoordMatrix_transpose_mulVec {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (e : E ≃ₗ[ℝ] (Fin d → ℝ)) (f : ι → Module.Dual ℝ E) (y : Fin d → ℝ) (i : ι) :
    ((polyhedronCoordMatrix e f)ᵀ *ᵥ y) i = -f i (e.symm y) := by
  conv_rhs =>
    rw [show y = ∑ k : Fin d, y k • Pi.single k (1 : ℝ) by ext k; simp [Pi.single_apply]]
  simp only [polyhedronCoordMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply, map_sum, map_smul, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma image_polyhedron_eq_qpFeasible {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (e : E ≃ₗ[ℝ] (Fin d → ℝ)) (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    e '' TauCeti.polyhedron f c =
      qpFeasible (polyhedronCoordMatrix e f) (-c) (emptyConstraintMatrix (Fin d)) Empty.elim := by
  have hmem (x : E) : x ∈ TauCeti.polyhedron f c ↔
      e x ∈ qpFeasible (polyhedronCoordMatrix e f) (-c) (emptyConstraintMatrix (Fin d))
        Empty.elim := by
    rw [TauCeti.mem_polyhedron, mem_qpFeasible_iff]
    have hH : (emptyConstraintMatrix (Fin d))ᵀ *ᵥ e x = Empty.elim := funext fun k ↦ k.elim
    simp only [Pi.le_def, polyhedronCoordMatrix_transpose_mulVec, e.symm_apply_apply,
      Pi.neg_apply, neg_le_neg_iff, hH, and_true]
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hmem x).mp hx,
    fun hy ↦ ⟨e.symm y, (hmem (e.symm y)).mpr (by simpa using hy), e.apply_symm_apply y⟩⟩

private lemma isExtreme_image_linearEquiv_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (P F₀ : Set E) :
    IsExtreme ℝ (e '' P) (e '' F₀) ↔ IsExtreme ℝ P F₀ := by
  refine ⟨fun he ↦ ⟨fun x hx ↦ e.injective.mem_set_image.mp (he.1 ⟨x, hx, rfl⟩),
    fun x₁ hx₁ x₂ hx₂ x hx ⟨a, b, ha, hb, hab, hcomb⟩ ↦
      e.injective.mem_set_image.mp (he.2 ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ⟨x, hx, rfl⟩
        ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hcomb]⟩)⟩, fun hP ↦ ?_⟩
  refine ⟨Set.image_mono hP.1, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ _ ⟨x, hx, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  exact ⟨x₁, hP.2 hx₁ hx₂ hx
    ⟨a, b, ha, hb, hab, e.injective (by simpa only [map_add, map_smul] using hcomb)⟩, rfl⟩

private lemma isFace_image_linearEquiv_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (P F₀ : Set E) :
    IsFace (e '' P) (e '' F₀) ↔ IsFace P F₀ := by
  rw [isFace_iff, isFace_iff, Set.image_nonempty, isExtreme_image_linearEquiv_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun hconv ↦ ?_, fun hconv ↦ hconv.linear_image e.toLinearMap⟩
  rw [show F₀ = e.symm '' (e '' F₀) by ext x; simp]; exact hconv.linear_image e.symm.toLinearMap

private lemma isMinimalFace_image_linearEquiv_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (P F₀ : Set E) :
    IsMinimalFace (e '' P) (e '' F₀) ↔ IsMinimalFace P F₀ := by
  rw [isMinimalFace_iff, isMinimalFace_iff, isFace_image_linearEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin F₁ hF₁ hsub ↦ ?_, fun hmin Q₁ hQ₁ hsub ↦ ?_⟩
  · have hEq := hmin (e '' F₁) ((isFace_image_linearEquiv_iff e P F₁).mpr hF₁) (Set.image_mono hsub)
    ext x; exact ⟨fun hx ↦ e.injective.mem_set_image.mp (hEq ▸ ⟨x, hx, rfl⟩),
      fun hx ↦ e.injective.mem_set_image.mp (hEq.symm ▸ ⟨x, hx, rfl⟩)⟩
  · have himg : e '' (e.symm '' Q₁) = Q₁ := by ext y; simp
    have hpre_face := (isFace_image_linearEquiv_iff e P (e.symm '' Q₁)).mp (himg.symm ▸ hQ₁)
    have hpre_sub : e.symm '' Q₁ ⊆ F₀ := by
      rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, rfl⟩ := hsub hy; simpa using hx
    have hEq := hmin (e.symm '' Q₁) hpre_face hpre_sub
    ext y; refine ⟨fun hy ↦ hsub hy, fun hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy; rw [← hEq] at hx
    obtain ⟨z, hz, hzeq⟩ := hx; exact (e.symm_apply_eq.mp hzeq) ▸ hz

private lemma mem_extremePoints_image_linearEquiv_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) {P : Set E} {x : E} :
    e x ∈ Set.extremePoints ℝ (e '' P) ↔ x ∈ Set.extremePoints ℝ P := by
  rw [← isFace_singleton_iff_mem_extremePoints, ← isFace_singleton_iff_mem_extremePoints,
    ← Set.image_singleton, isFace_image_linearEquiv_iff]

/-- **Corollary 6.1**: if `qpFeasible G g H h` has a unique extreme
point `v`, then `rltFeasible G g H h` has the unique extreme point `(v, symmOuter v)`. Moreover, if
`qpFeasible G g H h = {v}`, then `rltFeasible G g H h = {(v, symmOuter v)}`. -/
theorem extremePoints_rltFeasible_eq_singleton_of_unique_extremePoint
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ} {v : n → ℝ}
    (hv_uniq : Set.extremePoints ℝ (qpFeasible G g H h) = {v}) :
    Set.extremePoints ℝ (rltFeasible G g H h) = {(v, symmOuter v)} ∧
      (qpFeasible G g H h = {v} → rltFeasible G g H h = {(v, symmOuter v)}) := by
  classical
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite p
  have hv_ext : v ∈ Set.extremePoints ℝ (qpFeasible G g H h) := hv_uniq ▸ Set.mem_singleton v
  have hF₀_min : IsMinimalFace (qpFeasible G g H h) {v} :=
    isMinimalFace_singleton_iff_mem_extremePoints.mpr hv_ext
  have huniq_min : ∃! F₀, IsMinimalFace (qpFeasible G g H h) F₀ := by
    refine ⟨{v}, hF₀_min, fun F' hF' ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := hF'.isFace.nonempty
    have hker := minimalFace_eq_vadd_ker hF' hx₀
    have hsing : F' = {x₀} := by
      ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hx₀⟩
      rw [hker] at hy
      have hd_rec : y - x₀ ∈ qpRecession G H :=
        mem_qpRecession_iff.mpr ⟨hy.1.le, hy.2⟩
      have hnd_rec : -(y - x₀) ∈ qpRecession G H :=
        mem_qpRecession_iff.mpr
          ⟨by rw [Matrix.mulVec_neg, hy.1, neg_zero], by rw [Matrix.mulVec_neg, hy.2, neg_zero]⟩
      have hsub : v - (y - x₀) ∈ qpFeasible G g H h := by
        simpa only [sub_eq_add_neg, one_smul] using
          add_smul_mem_qpFeasible hv_ext.1 hnd_rec zero_le_one
      have hadd : v + (y - x₀) ∈ qpFeasible G g H h := by
        simpa only [one_smul] using add_smul_mem_qpFeasible hv_ext.1 hd_rec zero_le_one
      have h0 : y - x₀ = 0 :=
        ((mem_extremePoints_qpFeasible_iff_sub_add_mem hv_ext.1).mp hv_ext (y - x₀)).mp
          ⟨hsub, hadd⟩
      exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp h0)
    have hx₀_ext : x₀ ∈ Set.extremePoints ℝ (qpFeasible G g H h) :=
      isMinimalFace_singleton_iff_mem_extremePoints.mp (hsing ▸ hF')
    have hx₀_eq : x₀ = v := Set.mem_singleton_iff.mp (hv_uniq ▸ hx₀_ext)
    rw [hsing, hx₀_eq]
  let E := (n → ℝ) × Matrix.SymmFrobenius n
  let e : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  have hpoly_eq := rltFeasible_eq_polyhedron G g H h
  have himg := image_polyhedron_eq_qpFeasible e (rltConstraintFun G g H h)
    (rltConstraintBound n g h)
  rw [← hpoly_eq] at himg
  have hext_rlt : Set.extremePoints ℝ (rltFeasible G g H h) = {(v, symmOuter v)} := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_)
      (Set.singleton_subset_iff.mpr
        ((symmOuter_mem_extremePoints_rltFeasible_iff hv_ext.1).mpr hv_ext))
    have hez_ext : e z ∈ Set.extremePoints ℝ (qpFeasible
        (polyhedronCoordMatrix e (rltConstraintFun G g H h))
        (-rltConstraintBound n g h) (emptyConstraintMatrix _) Empty.elim) := by
      rw [← himg]
      exact (mem_extremePoints_image_linearEquiv_iff e).mpr hz
    obtain ⟨a, ha⟩ :=
      (mem_extremePoints_qpFeasible_iff_exists_unique_minimizer hez_ext.1).mp hez_ext
    let φ : E →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ a ⬝ᵥ e w
        map_add' := fun w₁ w₂ ↦ by rw [map_add, dotProduct_add]
        map_smul' := fun t w ↦ by
          simp [map_smul, dotProduct_smul, smul_eq_mul] }
    let Emat (p q : n) : Matrix.SymmFrobenius n :=
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.of fun i j ↦ (if i = p ∧ j = q then (1 : ℝ) else 0) +
          (if i = q ∧ j = p then 1 else 0))
        (by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, and_comm]; ring)
    have hQsymm : (Matrix.of fun p' q' : n ↦ φ (0, Emat p' q')).IsSymm := by
      ext p' q'
      change φ (0, Emat q' p') = φ (0, Emat p' q')
      refine congrArg (fun M ↦ φ (0, M)) (Matrix.SymmFrobenius.ext fun i j ↦ ?_)
      change (if i = q' ∧ j = p' then (1 : ℝ) else 0) + (if i = p' ∧ j = q' then 1 else 0) =
        (if i = p' ∧ j = q' then 1 else 0) + (if i = q' ∧ j = p' then 1 else 0)
      ring
    let Q : Matrix.SymmFrobenius n :=
      Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun p' q' : n ↦ φ (0, Emat p' q')) hQsymm
    let c : n → ℝ := fun p' ↦ φ (Pi.single p' 1, 0)
    have hφ_eq (w : E) : φ w = rltObj Q c w := by
      have hw_split : w = (w.1, 0) + (0, w.2) :=
        Prod.ext (add_zero w.1).symm (zero_add w.2).symm
      have hfst : (w.1, (0 : Matrix.SymmFrobenius n)) =
          ∑ p' : n, w.1 p' • (Pi.single p' 1, (0 : Matrix.SymmFrobenius n)) := by
        have hv1 : w.1 = ∑ p' : n, w.1 p' • Pi.single p' (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        calc (w.1, (0 : Matrix.SymmFrobenius n))
          _ = LinearMap.inl ℝ (n → ℝ) (Matrix.SymmFrobenius n)
                (∑ p' : n, w.1 p' • Pi.single p' 1) := by
              rw [← hv1]; rfl
          _ = ∑ p' : n, w.1 p' • (Pi.single p' 1, (0 : Matrix.SymmFrobenius n)) := by
              simp [map_sum, map_smul]
      have hsnd : ((0 : n → ℝ), w.2) =
          (1 / 2 : ℝ) • ∑ p' : n, ∑ q' : n, w.2.toMatrix p' q' • ((0 : n → ℝ), Emat p' q') := by
        have hw2 : w.2 = (1 / 2 : ℝ) • ∑ p' : n, ∑ q' : n, w.2.toMatrix p' q' • Emat p' q' := by
          set A : n → n → ℝ := w.2.toMatrix
          refine Matrix.SymmFrobenius.ext fun a b ↦ ?_
          have hsum_mat (s : Finset n) (f : n → Matrix.SymmFrobenius n) :
              (∑ x ∈ s, f x).toMatrix a b = ∑ x ∈ s, (f x).toMatrix a b := by
            induction s using Finset.induction_on with
            | empty => rfl
            | @insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx]
              exact congrArg (_ + ·) ih
          have hmat_eq : ((1 / 2 : ℝ) • ∑ p' : n, ∑ q' : n, A p' q' • Emat p' q').toMatrix a b =
              (1 / 2 : ℝ) * ∑ p' : n, ∑ q' : n, A p' q' * (Emat p' q').toMatrix a b := by
            have h1 : (∑ p' : n, ∑ q' : n, A p' q' • Emat p' q').toMatrix a b =
                ∑ p' : n, ∑ q' : n, A p' q' * (Emat p' q').toMatrix a b :=
              (hsum_mat Finset.univ _).trans
                (Finset.sum_congr rfl fun p' _ ↦ hsum_mat Finset.univ _)
            exact congrArg ((1 / 2 : ℝ) * ·) h1
          rw [hmat_eq]
          have hE_ab (p' q' : n) : (Emat p' q').toMatrix a b =
              (if a = p' ∧ b = q' then (1 : ℝ) else 0) +
                (if a = q' ∧ b = p' then 1 else 0) := rfl
          simp_rw [hE_ab]
          have h1 : (∑ p' : n, ∑ q' : n, A p' q' *
              ((if a = p' ∧ b = q' then (1 : ℝ) else 0) +
                (if a = q' ∧ b = p' then 1 else 0))) =
              A a b + A b a := by
            simp only [mul_add, Finset.sum_add_distrib]
            have s1 : (∑ p' : n, ∑ q' : n, A p' q' *
                (if a = p' ∧ b = q' then (1 : ℝ) else 0)) = A a b := by
              rw [Finset.sum_eq_single a]
              · rw [Finset.sum_eq_single b]
                · simp
                · intro q' _ hq; simp [hq.symm]
                · intro hm; exact False.elim (hm (Finset.mem_univ b))
              · intro p' _ hp; exact Finset.sum_eq_zero fun q' _ ↦ by simp [hp.symm]
              · intro hm; exact False.elim (hm (Finset.mem_univ a))
            have s2 : (∑ p' : n, ∑ q' : n, A p' q' *
                (if a = q' ∧ b = p' then (1 : ℝ) else 0)) = A b a := by
              rw [Finset.sum_eq_single b]
              · rw [Finset.sum_eq_single a]
                · simp
                · intro q' _ hq; simp [hq.symm]
                · intro hm; exact False.elim (hm (Finset.mem_univ a))
              · intro p' _ hp; exact Finset.sum_eq_zero fun q' _ ↦ by simp [hp.symm]
              · intro hm; exact False.elim (hm (Finset.mem_univ b))
            rw [s1, s2]
          have hsym : A b a = A a b := w.2.toMatrix_apply_comm b a
          rw [h1, hsym]; ring
        calc ((0 : n → ℝ), w.2)
          _ = LinearMap.inr ℝ (n → ℝ) (Matrix.SymmFrobenius n)
                ((1 / 2 : ℝ) • ∑ p' : n, ∑ q' : n, w.2.toMatrix p' q' • Emat p' q') := by
              rw [← hw2]; rfl
          _ = (1 / 2 : ℝ) • ∑ p' : n, ∑ q' : n,
                w.2.toMatrix p' q' • ((0 : n → ℝ), Emat p' q') := by
              simp [map_smul, map_sum]
      conv_lhs => rw [hw_split, map_add, hfst, hsnd, map_sum, map_smul, map_sum]
      simp_rw [map_sum, map_smul, smul_eq_mul]
      rw [rltObj_def, add_comm (1 / 2 * inner ℝ Q w.2), dotProduct,
        Matrix.SymmFrobenius.inner_eq_sum]
      have hQ_entry (i j : n) : Q.toMatrix i j = φ (0, Emat i j) := rfl
      simp_rw [hQ_entry]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _) ?_
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hz_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) z := by
      intro w hw; change rltObj Q c z ≤ rltObj Q c w
      rw [← hφ_eq z, ← hφ_eq w]
      exact (ha (e w) (himg ▸ Set.mem_image_of_mem e hw)).1
    have hrlt_eq : rltOptVal Q c G g H h = (rltObj Q c z : EReal) :=
      ((isMinOn_iff_rltObj_eq_rltOptVal hz.1).mp hz_min).symm
    have hexact : rltOptVal Q c G g H h = qpOptVal Q c G g H h :=
      (rltOptVal_eq_qpOptVal_or_eq_bot_of_unique_minimalFace huniq_min).resolve_right
        (by rw [hrlt_eq]; exact EReal.coe_ne_bot _)
    have hv_rlt : (v, symmOuter v) ∈ rltFeasible G g H h := symmOuter_mem_rltFeasible hv_ext.1
    have hle_zv : rltObj Q c z ≤ rltObj Q c (v, symmOuter v) := hz_min hv_rlt
    have hqp_fin : qpOptVal Q c G g H h ≠ ⊤ ∧ qpOptVal Q c G g H h ≠ ⊥ :=
      ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (qpOptVal_le_of_mem hv_ext.1),
       fun hbot ↦ EReal.coe_ne_bot _ (hrlt_eq.symm.trans (hexact.trans hbot))⟩
    obtain ⟨F₁, hF₁, w₁, hw₁, hw₁_min⟩ :=
      (rltOptVal_eq_qpOptVal_iff_exists_minimalFace_isMinOn ⟨v, hv_ext.1⟩ hqp_fin).1.mp hexact
    have hw₁_eq : w₁ = v := Set.mem_singleton_iff.mp ((huniq_min.unique hF₁ hF₀_min) ▸ hw₁)
    have hle_vz : rltObj Q c (v, symmOuter v) ≤ rltObj Q c z :=
      (hw₁_eq ▸ hw₁_min) hz.1
    have heq_obj : a ⬝ᵥ e (v, symmOuter v) = a ⬝ᵥ e z := by
      change φ (v, symmOuter v) = φ z; rw [hφ_eq, hφ_eq]; linarith
    exact Set.mem_singleton_iff.mpr
      (e.injective
        ((ha (e (v, symmOuter v)) (himg ▸ Set.mem_image_of_mem e hv_rlt)).2 heq_obj)).symm
  refine ⟨hext_rlt, fun hF_sing ↦ ?_⟩
  have hqp_bdd : (qpFeasible G g H h).Nonempty ∧ Bornology.IsBounded (qpFeasible G g H h) := by
    rw [hF_sing]; exact ⟨Set.singleton_nonempty v, Bornology.isBounded_singleton⟩
  obtain ⟨hne_rlt, hbdd_rlt⟩ :=
    (nonempty_and_isBounded_qpFeasible_iff_rltFeasible G g H h).mp hqp_bdd
  have hrec_rlt : rltRecession G g H h = {0} :=
    (isBounded_rltFeasible_iff_rltRecession_eq_singleton_zero hne_rlt).mp hbdd_rlt
  obtain ⟨s, F_fam, z_rep, hs, _, hmin_fam, _, hz_mem, hdecomp⟩ :=
    exists_minimalFace_reps_rltFeasible_decomp hne_rlt
  have hz_eq (i : Fin s) : z_rep i = (v, symmOuter v) := by
    have hsing_i : F_fam i = {z_rep i} := by
      refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.singleton_subset_iff.mpr (hz_mem i))
      have hF_i : IsMinimalFace (rltFeasible G g H h) (F_fam i) := hmin_fam i
      have hmin_img : IsMinimalFace (e '' rltFeasible G g H h) (e '' F_fam i) :=
        (isMinimalFace_image_linearEquiv_iff e (rltFeasible G g H h) (F_fam i)).mpr hF_i
      rw [himg] at hmin_img
      have hker_img := minimalFace_eq_vadd_ker hmin_img (Set.mem_image_of_mem e (hz_mem i))
      have hew_ker :
          (polyhedronCoordMatrix e (rltConstraintFun G g H h))ᵀ *ᵥ (e w - e (z_rep i)) = 0 ∧
            (emptyConstraintMatrix _)ᵀ *ᵥ (e w - e (z_rep i)) = 0 := by
        have hw_img := Set.mem_image_of_mem e hw
        rwa [hker_img] at hw_img
      have hd_rec : w - z_rep i ∈ rltRecession G g H h := by
        have hcon (k) : rltConstraintFun G g H h k (w - z_rep i) = 0 := by
          have hk := congrFun hew_ker.1 k
          rw [polyhedronCoordMatrix_transpose_mulVec, ← map_sub, e.symm_apply_apply] at hk
          exact neg_eq_zero.mp hk
        rw [mem_rltRecession_iff]
        refine ⟨fun idx ↦ ?_, funext fun k ↦ ?_, ?_, fun a b ↦ ?_⟩
        · have h0 := hcon (Sum.inl idx)
          simp only [rltConstraintFun_inl, neg_eq_zero] at h0; exact h0.le
        · have h0 := hcon (Sum.inr (Sum.inl (Sum.inl k)))
          simp only [rltConstraintFun_inr_inl_inl, neg_eq_zero] at h0; exact h0
        · ext k r
          have h0 := hcon (Sum.inr (Sum.inr (Sum.inl (Sum.inl (k, r)))))
          simp only [rltConstraintFun_inr_inr_inl_inl, neg_eq_zero] at h0
          exact h0
        · have h0 := hcon (Sum.inr (Sum.inr (Sum.inr (a, b))))
          simp only [rltConstraintFun_inr_inr_inr] at h0; exact h0.ge
      rw [hrec_rlt, Set.mem_singleton_iff, sub_eq_zero] at hd_rec
      exact Set.mem_singleton_iff.mpr hd_rec
    have hz_ext : z_rep i ∈ Set.extremePoints ℝ (rltFeasible G g H h) :=
      isMinimalFace_singleton_iff_mem_extremePoints.mp (hsing_i ▸ hmin_fam i)
    exact Set.mem_singleton_iff.mp (hext_rlt ▸ hz_ext)
  have hrange : Set.range z_rep = {(v, symmOuter v)} := by
    ext w; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨i, rfl⟩; exact hz_eq i,
      by rintro rfl; exact ⟨⟨0, hs⟩, hz_eq ⟨0, hs⟩⟩⟩
  rw [hdecomp, hrange, convexHull_singleton, hrec_rlt, Set.singleton_add_singleton, add_zero]

end UniqueMinimalFace

end Papers.arxiv_2303_15073
