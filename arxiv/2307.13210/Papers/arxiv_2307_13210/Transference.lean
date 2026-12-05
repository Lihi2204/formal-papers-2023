module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain and Benjamin Ward,
   "Weighted Twisted Inhomogeneous Diophantine Approximation", arXiv:2307.13210,
   https://arxiv.org/abs/2307.13210 (published in Nonlinearity, 2024-10-28,
   DOI: https://doi.org/10.1088/1361-6544/ad871b). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (and formalization
   discrepancies documented in README.md#formalization-notes); no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2307_13210.WeylEquidistribution

import PaperLib.NumberTheory.GeometryOfNumbers.InhomogeneousTransference

/-!
# Weighted Inhomogeneous Transference, Twisted Dirichlet Corollary, and Equidistribution

Formalization of Section 2.2 of Mumtaz Hussain and Benjamin Ward,
*Weighted Twisted Inhomogeneous Diophantine Approximation* (`arXiv:2307.13210`):

1. The weighted transference constant `transferenceConst` (`c₁`) together with its defining
   formula, positivity / lower-bound `1 ≤ transferenceConst`, and representation as
   `((C ^ (-n) * N ^ (-m) + 1) / 2) ^ (min_{i,j} {v_i, α_j})⁻¹`.
2. Weighted inhomogeneous transference (`exists_int_abs_mulVec_sub_lt_of_forall_ne_zero`,
   `exists_int_weightedSupNorm_sub_lt_of_forall_ne_zero`,
   `exists_int_weightedSupNorm_sub_le_of_forall_ne_zero`), deduced from Cassels's inhomogeneous
   transference theorem (`Matrix.exists_int_abs_mulVec_sub_lt`) applied to a diagonal-scaled
   block matrix on `Fin n ⊕ Fin m`.
3. The Dirichlet-type corollary for `(v, α)`-non-singular matrices (`dirichletTransferenceConst`,
   `exists_pos_le_one_dirichlet_threshold`, `twisted_dirichlet_of_mem_returnLevelSet`,
   `exists_returnLevelSet_infinite_dirichlet`, `twisted_dirichlet`) over return levels
   `ℓ ∈ returnLevelSet v α A ε`.
4. Non-singular inhomogeneous density (`approx_of_not_isWeightedSingular`), the Kronecker
   transpose condition (`transpose_mulVec_notMem_int_of_not_isWeightedSingular`), and weighted
   multivariate Weyl equidistribution on open balls in `[0, 1]^n`
   (`tendsto_card_fractVec_mulVec_mem_ball_div_card_of_not_isWeightedSingular`,
   `tendsto_card_fractVec_mulVec_mem_ball_div_two_pow_of_not_isWeightedSingular`).
5. Concrete non-vacuity witnesses on `Matrix.diagonal (fun _ : Fin 2 ↦ √2)` using
   `not_isWeightedSingular_sqrt_two_diag_finTwo`.

## Main declarations

All declarations live in `Papers.arxiv_2307_13210`:

- `transferenceConst`, `transferenceConst_def`, `transferenceConst_eq_max_sup'`,
  `one_le_transferenceConst`, `transferenceConst_eq_rpow_min`: weighted transference constant `c₁`.
- `exists_int_abs_mulVec_sub_lt_of_forall_ne_zero`,
  `exists_int_weightedSupNorm_sub_lt_of_forall_ne_zero`,
  `exists_int_weightedSupNorm_sub_le_of_forall_ne_zero`: weighted inhomogeneous transference.
- `dirichletTransferenceConst`, `dirichletTransferenceConst_def`,
  `one_le_dirichletTransferenceConst`, `dirichletTransferenceConst_eq_transferenceConst`,
  `exists_pos_le_one_dirichlet_threshold`, `twisted_dirichlet_of_mem_returnLevelSet`,
  `exists_returnLevelSet_infinite_dirichlet`, `twisted_dirichlet`,
  `finite_returnLevelSet_of_one_lt`: twisted Dirichlet theorem along
  `returnLevelSet v α A ε` and finiteness of `returnLevelSet v α A ε` for `1 < ε`.
- `approx_of_not_isWeightedSingular`,
  `transpose_mulVec_notMem_int_of_not_isWeightedSingular`,
  `tendsto_card_fractVec_mulVec_mem_ball_div_card_of_not_isWeightedSingular`,
  `tendsto_card_fractVec_mulVec_mem_ball_div_two_pow_of_not_isWeightedSingular`: non-singular
  density, Kronecker transpose criterion, and weighted Weyl equidistribution.
- `exists_returnLevelSet_infinite_dirichlet_sqrt_two_diag_finTwo`,
  `tendsto_fractVec_sqrt_two_diag_div_card_of_not_isWeightedSingular`: concrete
  non-vacuity witnesses on `Matrix.diagonal (fun _ : Fin 2 ↦ √2)`.

## Source correspondence

From `main.tex` Section 2.2:
- Lemma `\ref{inhomogeneous transference}` (`main.tex:519-570`): `transferenceConst`,
  `exists_int_abs_mulVec_sub_lt_of_forall_ne_zero`,
  `exists_int_weightedSupNorm_sub_lt_of_forall_ne_zero`,
  `exists_int_weightedSupNorm_sub_le_of_forall_ne_zero`.
- Corollary `\ref{twisted_dirichlet}` (`main.tex:573-586`): `dirichletTransferenceConst`,
  `exists_pos_le_one_dirichlet_threshold`, `twisted_dirichlet_of_mem_returnLevelSet`,
  `exists_returnLevelSet_infinite_dirichlet`, `twisted_dirichlet`.
- Paragraph preceding Lemma `\ref{weyl kim}` (`main.tex:589`):
  `approx_of_not_isWeightedSingular`, `transpose_mulVec_notMem_int_of_not_isWeightedSingular`.
- Lemma `\ref{weyl kim}` (`main.tex:590-596`):
  `tendsto_card_fractVec_mulVec_mem_ball_div_card_of_not_isWeightedSingular`,
  `tendsto_card_fractVec_mulVec_mem_ball_div_two_pow_of_not_isWeightedSingular`.

## Formalization notes

In `main.tex`:
- In the proof of Lemma `\ref{inhomogeneous transference}` (`main.tex:569`), the inhomogeneous
  solution `(q, p)` is written in `\Z^{n+m}\setminus\{0\}` (whereas `(0, 0)` can be the solution
  when `b` is near `0`, and the lemma statement on line 531 correctly has `(q, p) ∈ \Z^{m+n}`).
- In Corollary `\ref{twisted_dirichlet}` (`main.tex:585`), substituting `C = ε 2^{-ℓ m / n}` and
  `N = 2^ℓ` directly into Lemma `\ref{inhomogeneous transference}` introduces factors of `ε ^ v_i`
  and `ε ^ (v_i)⁻¹`; scaling row `i` directly by `ε 2^{-ℓ v_i m / n}` and column `j` by
  `2^{ℓ α_j}` in Cassels's theorem yields the exact `(q, p)` bound of Corollary
  `\ref{twisted_dirichlet}` whenever `0 < ε ≤ 1` (using `ε ≤ 1` to exclude `(q = 0, p ≠ 0)`), and
  `exists_pos_le_one_dirichlet_threshold` additionally establishes the small-`ε` comparison bound
  `((ε ^ (-n) + 1) / 2) * ε ^ v_i ≤ ε * c₂`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2307_13210

/-! ### Transference constant -/

/-- The weighted inhomogeneous transference constant `c₁`, defined as
`max_{i,j} { D ^ (v i)⁻¹, D ^ (α j)⁻¹ }` with `D = (C ^ (-n) * N ^ (-m) + 1) / 2`, returning `0` on
an empty factor. -/
noncomputable def transferenceConst {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ) (C N : ℝ) : ℝ :=
  let D : ℝ := (C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2
  max
    (if hn : n = 0 then 0 else
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ D ^ (v i)⁻¹)
    (if hm : m = 0 then 0 else
      let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ D ^ (α j)⁻¹)

/-- Explicit defining formula for `transferenceConst`. -/
theorem transferenceConst_def {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ) (C N : ℝ) :
    transferenceConst v α C N =
      let D : ℝ := (C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2
      max
        (if hn : n = 0 then 0 else
          let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
          Finset.univ.sup' Finset.univ_nonempty fun i ↦ D ^ (v i)⁻¹)
        (if hm : m = 0 then 0 else
          let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ D ^ (α j)⁻¹) :=
  rfl

@[simp, grind =]
theorem transferenceConst_zero_zero (v : Fin 0 → ℝ) (α : Fin 0 → ℝ) (C N : ℝ) :
    transferenceConst v α C N = 0 := by
  simp [transferenceConst_def]

/-- When both `Fin n` and `Fin m` are nonempty, `transferenceConst` equals the maximum of the two
coordinate `Finset.sup'` expressions. -/
theorem transferenceConst_eq_max_sup' {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (v : Fin n → ℝ) (α : Fin m → ℝ) (C N : ℝ) :
    transferenceConst v α C N =
      let D : ℝ := (C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2
      max
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ D ^ (v i)⁻¹)
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ D ^ (α j)⁻¹) := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr inferInstance)
  have hm : m ≠ 0 := Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr inferInstance)
  simp only [transferenceConst_def, hn, hm, ↓reduceDIte]

private lemma rpow_inv_le_transferenceConst_left {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (C N : ℝ) (i : Fin n) :
    ((C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2) ^ (v i)⁻¹ ≤ transferenceConst v α C N := by
  have _ : Nonempty (Fin n) := ⟨i⟩
  have hn : n ≠ 0 := Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr inferInstance)
  rw [transferenceConst_def]
  simp only [hn, ↓reduceDIte]
  exact (Finset.le_sup' (fun k : Fin n ↦ ((C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2) ^ (v k)⁻¹)
    (Finset.mem_univ i)).trans (le_max_left _ _)

private lemma rpow_inv_le_transferenceConst_right {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (C N : ℝ) (j : Fin m) :
    ((C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2) ^ (α j)⁻¹ ≤ transferenceConst v α C N := by
  have _ : Nonempty (Fin m) := ⟨j⟩
  have hm : m ≠ 0 := Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr inferInstance)
  rw [transferenceConst_def]
  simp only [hm, ↓reduceDIte]
  exact (Finset.le_sup' (fun k : Fin m ↦ ((C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2) ^ (α k)⁻¹)
    (Finset.mem_univ j)).trans (le_max_right _ _)

/-- For `1 ≤ n`, `1 ≤ m`, positive weights `v`, `α`, and `1 ≤ (C ^ (-n) * N ^ (-m) + 1) / 2`,
`transferenceConst v α C N` equals `((C ^ (-n) * N ^ (-m) + 1) / 2) ^ (min_{i,j} {v_i, α_j})⁻¹`.
-/
theorem transferenceConst_eq_rpow_min {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : ∀ i, 0 < v i) (hα : ∀ j, 0 < α j)
    {C N : ℝ} (hD : 1 ≤ (C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    transferenceConst v α C N =
      ((C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2) ^
        (min (Finset.univ.inf' Finset.univ_nonempty v)
          (Finset.univ.inf' Finset.univ_nonempty α))⁻¹ := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let D : ℝ := (C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let αmin : ℝ := Finset.univ.inf' Finset.univ_nonempty α
  let wmin : ℝ := min vmin αmin
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hv i
  have hαmin_pos : 0 < αmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hα j
  have hwmin_pos : 0 < wmin := lt_min hvmin_pos hαmin_pos
  refine le_antisymm ?_ ?_
  · rw [transferenceConst_eq_max_sup']
    refine max_le (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
    · have hle : wmin ≤ v i := (min_le_left vmin αmin).trans (Finset.inf'_le v (Finset.mem_univ i))
      have hinv : (v i)⁻¹ ≤ wmin⁻¹ := (inv_le_inv₀ (hv i) hwmin_pos).mpr hle
      exact Real.rpow_le_rpow_of_exponent_le hD hinv
    · have hle : wmin ≤ α j := (min_le_right vmin αmin).trans (Finset.inf'_le α (Finset.mem_univ j))
      have hinv : (α j)⁻¹ ≤ wmin⁻¹ := (inv_le_inv₀ (hα j) hwmin_pos).mpr hle
      exact Real.rpow_le_rpow_of_exponent_le hD hinv
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
    rcases le_total vmin αmin with hmin | hmin
    · have hw : wmin = v i₀ := (min_eq_left hmin).trans hi₀
      rw [show min vmin αmin = wmin from rfl, hw]
      exact rpow_inv_le_transferenceConst_left v α C N i₀
    · have hw : wmin = α j₀ := (min_eq_right hmin).trans hj₀
      rw [show min vmin αmin = wmin from rfl, hw]
      exact rpow_inv_le_transferenceConst_right v α C N j₀

/-- For `1 ≤ n`, `1 ≤ m`, positive weights `v`, `α`, and `1 ≤ C ^ (-n) * N ^ (-m)`, we have
`1 ≤ transferenceConst v α C N`. -/
theorem one_le_transferenceConst {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : ∀ i, 0 < v i) (hα : ∀ j, 0 < α j)
    {C N : ℝ} (hCN : 1 ≤ C ^ (-(n : ℝ)) * N ^ (-(m : ℝ))) :
    1 ≤ transferenceConst v α C N := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hD : 1 ≤ (C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2 := by linarith
  rw [transferenceConst_eq_rpow_min hn hm hv hα hD]
  have hvmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty v :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hv i
  have hαmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty α :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hα j
  have hwmin_pos : 0 < min (Finset.univ.inf' Finset.univ_nonempty v)
      (Finset.univ.inf' Finset.univ_nonempty α) := lt_min hvmin_pos hαmin_pos
  exact Real.one_le_rpow hD (inv_pos.mpr hwmin_pos).le

/-! ### Weighted inhomogeneous transference lemma -/

private lemma exists_int_abs_mulVec_sub_lt_scaled {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (A : Matrix (Fin n) (Fin m) ℝ) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    {r : Fin m → ℝ} (hr : ∀ j, 0 < r j)
    (hhom : ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), (q, p) ≠ (0, 0) →
      (∃ i : Fin n, c i ≤ |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)|) ∨
        (∃ j : Fin m, r j ≤ |(q j : ℝ)|))
    (b : Fin n → ℝ) :
    1 ≤ (∏ i : Fin n, (c i)⁻¹) * (∏ j : Fin m, (r j)⁻¹) ∧
      ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
        (∀ i : Fin n,
          |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
            (((∏ i : Fin n, (c i)⁻¹) * (∏ j : Fin m, (r j)⁻¹) + 1) / 2) * c i) ∧
        (∀ j : Fin m,
          |(q j : ℝ)| <
            (((∏ i : Fin n, (c i)⁻¹) * (∏ j : Fin m, (r j)⁻¹) + 1) / 2) * r j) := by
  classical
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let D₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (c i)⁻¹
  let D₂ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j ↦ (r j)⁻¹
  let M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (-D₁) (D₁ * A) 0 D₂
  have hM_mul (u : Fin n ⊕ Fin m → ℝ) :
      (∀ i : Fin n, (M *ᵥ u) (Sum.inl i) =
        (c i)⁻¹ * ((A *ᵥ (fun j ↦ u (Sum.inr j))) i - u (Sum.inl i))) ∧
      (∀ j : Fin m, (M *ᵥ u) (Sum.inr j) = (r j)⁻¹ * u (Sum.inr j)) := by
    constructor
    · intro i
      simp only [M, D₁, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, Matrix.neg_mulVec,
        Pi.neg_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Function.comp_def]
      ring
    · intro j
      simp only [M, D₂, Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.zero_mulVec, zero_add,
        Matrix.mulVec_diagonal, Function.comp_apply]
  let P : ℝ := (∏ i : Fin n, (c i)⁻¹) * (∏ j : Fin m, (r j)⁻¹)
  have hP_pos : 0 < P :=
    mul_pos (Finset.prod_pos fun i _ ↦ inv_pos.mpr (hc i))
      (Finset.prod_pos fun j _ ↦ inv_pos.mpr (hr j))
  have hdet_abs : |M.det| = P := by
    have hdet_eq : M.det = (-D₁).det * D₂.det := Matrix.det_fromBlocks_zero₂₁ (-D₁) (D₁ * A) D₂
    have hD1 : (-D₁).det = ∏ i : Fin n, -(c i)⁻¹ := by
      have hneg : -D₁ = Matrix.diagonal fun i ↦ -(c i)⁻¹ := by
        ext i j
        by_cases hij : i = j <;> simp [D₁, hij]
      rw [hneg, Matrix.det_diagonal]
    have hD2 : D₂.det = ∏ j : Fin m, (r j)⁻¹ := Matrix.det_diagonal
    rw [hdet_eq, hD1, hD2, abs_mul, Finset.abs_prod, Finset.abs_prod]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [abs_neg, abs_of_pos (inv_pos.mpr (hc i))]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [abs_of_pos (inv_pos.mpr (hr j))]
  have hdet_ne : M.det ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hdet_abs; linarith
  have hM_hom : ∀ u : Fin n ⊕ Fin m → ℤ, u ≠ 0 →
      ∃ x : Fin n ⊕ Fin m, 1 ≤ |(M *ᵥ (fun y ↦ (u y : ℝ))) x| := by
    intro u hu
    let p : Fin n → ℤ := fun i ↦ u (Sum.inl i)
    let q : Fin m → ℤ := fun j ↦ u (Sum.inr j)
    have hqp_ne : (q, p) ≠ (0, 0) := fun h0 ↦ hu <| funext fun x ↦ by
      rcases x with i | j
      · exact congrFun (congrArg Prod.snd h0) i
      · exact congrFun (congrArg Prod.fst h0) j
    rcases hhom q p hqp_ne with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine ⟨Sum.inl i, ?_⟩
      rw [(hM_mul (fun y ↦ (u y : ℝ))).1 i, abs_mul, abs_of_pos (inv_pos.mpr (hc i))]
      rwa [one_le_inv_mul₀ (hc i)]
    · refine ⟨Sum.inr j, ?_⟩
      rw [(hM_mul (fun y ↦ (u y : ℝ))).2 j, abs_mul, abs_of_pos (inv_pos.mpr (hr j))]
      rwa [one_le_inv_mul₀ (hr j)]
  have hdet_ge : 1 ≤ P :=
    hdet_abs ▸ Matrix.one_le_abs_det_of_forall_int_ne_zero M hdet_ne hM_hom
  let bStar : Fin n ⊕ Fin m → ℝ := Sum.elim (fun i ↦ (c i)⁻¹ * b i) 0
  obtain ⟨u, hu⟩ := Matrix.exists_int_abs_mulVec_sub_lt M hdet_ne hM_hom bStar
  refine ⟨hdet_ge, fun j ↦ u (Sum.inr j), fun i ↦ u (Sum.inl i), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := hu (Sum.inl i)
    rw [(hM_mul (fun y ↦ (u y : ℝ))).1 i, hdet_abs] at hi
    have hfact : (c i)⁻¹ * ((A *ᵥ (fun j ↦ (u (Sum.inr j) : ℝ))) i - (u (Sum.inl i) : ℝ)) -
        bStar (Sum.inl i) =
        (c i)⁻¹ * ((A *ᵥ (fun j ↦ (u (Sum.inr j) : ℝ))) i - b i - (u (Sum.inl i) : ℝ)) := by
      simp only [bStar, Sum.elim_inl]; ring
    rw [hfact, abs_mul, abs_of_pos (inv_pos.mpr (hc i))] at hi
    have hmul := mul_lt_mul_of_pos_right hi (hc i)
    have hcancel : (c i)⁻¹ * |(A *ᵥ (fun j ↦ (u (Sum.inr j) : ℝ))) i - b i -
        (u (Sum.inl i) : ℝ)| * c i =
        |(A *ᵥ (fun j ↦ (u (Sum.inr j) : ℝ))) i - b i - (u (Sum.inl i) : ℝ)| := by
      field_simp [(hc i).ne']
    rwa [hcancel] at hmul
  · have hj := hu (Sum.inr j)
    rw [(hM_mul (fun y ↦ (u y : ℝ))).2 j, hdet_abs] at hj
    simp only [bStar, Sum.elim_inr, Pi.zero_apply, sub_zero, abs_mul,
      abs_of_pos (inv_pos.mpr (hr j))] at hj
    have hmul := mul_lt_mul_of_pos_right hj (hr j)
    have hcancel : (r j)⁻¹ * |(u (Sum.inr j) : ℝ)| * r j = |(u (Sum.inr j) : ℝ)| := by
      field_simp [(hr j).ne']
    rwa [hcancel] at hmul

/-- **Weighted inhomogeneous transference (coordinatewise form)**: if no nonzero integer pair
`(q, p)` solves both `|A q - p|_v < C` and `|q|_α < N`, then `1 ≤ C ^ (-n) * N ^ (-m)` and for
every target `b : Fin n → ℝ` there exists `(q, p)` with coordinatewise bounds
`|(A q)_i - b_i - p_i| < ((C ^ (-n) * N ^ (-m) + 1) / 2) * C ^ (v i)` and
`|q_j| < ((C ^ (-n) * N ^ (-m) + 1) / 2) * N ^ (α j)`. -/
theorem exists_int_abs_mulVec_sub_lt_of_forall_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    (A : Matrix (Fin n) (Fin m) ℝ) {C N : ℝ} (hC : 0 < C) (hN : 0 < N)
    (hhom : ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), (q, p) ≠ (0, 0) →
      C ≤ weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) ∨
        N ≤ weightedIntSupNorm α q)
    (b : Fin n → ℝ) :
    1 ≤ C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) ∧
      ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
        (∀ i : Fin n,
          |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
            ((C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2) * C ^ (v i)) ∧
        (∀ j : Fin m,
          |(q j : ℝ)| < ((C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2) * N ^ (α j)) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let c : Fin n → ℝ := fun i ↦ C ^ (v i)
  let r : Fin m → ℝ := fun j ↦ N ^ (α j)
  have hc (i : Fin n) : 0 < c i := Real.rpow_pos_of_pos hC (v i)
  have hr (j : Fin m) : 0 < r j := Real.rpow_pos_of_pos hN (α j)
  have hprod : (∏ i : Fin n, (c i)⁻¹) * (∏ j : Fin m, (r j)⁻¹) =
      C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) := by
    have hc_prod : ∏ i : Fin n, (c i)⁻¹ = C ^ (-(n : ℝ)) := by
      have hinv (i : Fin n) : (c i)⁻¹ = C ^ (-v i) := by
        simp [c, Real.rpow_neg hC.le]
      simp_rw [hinv, ← Real.rpow_sum_of_pos hC, Finset.sum_neg_distrib, hv.sum_eq]
    have hr_prod : ∏ j : Fin m, (r j)⁻¹ = N ^ (-(m : ℝ)) := by
      have hinv (j : Fin m) : (r j)⁻¹ = N ^ (-α j) := by
        simp [r, Real.rpow_neg hN.le]
      simp_rw [hinv, ← Real.rpow_sum_of_pos hN, Finset.sum_neg_distrib, hα.sum_eq]
    rw [hc_prod, hr_prod]
  have hhom' : ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), (q, p) ≠ (0, 0) →
      (∃ i : Fin n, c i ≤ |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)|) ∨
        (∃ j : Fin m, r j ≤ |(q j : ℝ)|) := by
    intro q p hqp
    rcases hhom q p hqp with hC_le | hN_le
    · left
      rw [weightedSupNorm_eq_sup'] at hC_le
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k : Fin n ↦ |(A *ᵥ (fun j ↦ (q j : ℝ))) k - (p k : ℝ)| ^ (v k)⁻¹)
      refine ⟨i, ?_⟩
      have hpow := Real.rpow_le_rpow hC.le (hi ▸ hC_le) (hv.nonneg i)
      rwa [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ (hv.pos i).ne', Real.rpow_one] at hpow
    · right
      rw [weightedIntSupNorm_def, weightedSupNorm_eq_sup'] at hN_le
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k : Fin m ↦ |(q k : ℝ)| ^ (α k)⁻¹)
      refine ⟨j, ?_⟩
      have hpow := Real.rpow_le_rpow hN.le (hj ▸ hN_le) (hα.nonneg j)
      rwa [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ (hα.pos j).ne', Real.rpow_one] at hpow
  simpa only [hprod] using
    exists_int_abs_mulVec_sub_lt_scaled hn hm A hc hr hhom' b

/-- **Weighted inhomogeneous transference (strict quasi-norm form)**: under the homogeneous
assumption of `exists_int_abs_mulVec_sub_lt_of_forall_ne_zero`, we have
`1 ≤ C ^ (-n) * N ^ (-m)` and for every `b : Fin n → ℝ` there exists `(q, p)` with
`weightedSupNorm v (A q - b - p) < transferenceConst v α C N * C` and
`weightedIntSupNorm α q < transferenceConst v α C N * N`. -/
theorem exists_int_weightedSupNorm_sub_lt_of_forall_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    (A : Matrix (Fin n) (Fin m) ℝ) {C N : ℝ} (hC : 0 < C) (hN : 0 < N)
    (hhom : ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), (q, p) ≠ (0, 0) →
      C ≤ weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) ∨
        N ≤ weightedIntSupNorm α q)
    (b : Fin n → ℝ) :
    1 ≤ C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) ∧
      ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
        weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)) <
            transferenceConst v α C N * C ∧
          weightedIntSupNorm α q < transferenceConst v α C N * N := by
  obtain ⟨hCN, q, p, hq_v, hq_α⟩ :=
    exists_int_abs_mulVec_sub_lt_of_forall_ne_zero hn hm hv hα A hC hN hhom b
  have hc1 : 1 ≤ transferenceConst v α C N :=
    one_le_transferenceConst hn hm hv.pos hα.pos hCN
  have hD_pos : 0 < (C ^ (-(n : ℝ)) * N ^ (-(m : ℝ)) + 1) / 2 := by linarith
  refine ⟨hCN, q, p, ?_, ?_⟩
  · rw [weightedSupNorm_lt_iff (mul_pos (zero_lt_one.trans_le hc1) hC)]
    intro i
    have hpow := Real.rpow_lt_rpow (abs_nonneg _) (hq_v i) (inv_pos.mpr (hv.pos i))
    rw [Real.mul_rpow hD_pos.le (Real.rpow_nonneg hC.le _), ← Real.rpow_mul hC.le,
      mul_inv_cancel₀ (hv.pos i).ne', Real.rpow_one] at hpow
    refine hpow.trans_le (mul_le_mul_of_nonneg_right ?_ hC.le)
    exact rpow_inv_le_transferenceConst_left v α C N i
  · rw [weightedIntSupNorm_lt_iff (mul_pos (zero_lt_one.trans_le hc1) hN)]
    intro j
    have hpow := Real.rpow_lt_rpow (abs_nonneg _) (hq_α j) (inv_pos.mpr (hα.pos j))
    rw [Real.mul_rpow hD_pos.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le,
      mul_inv_cancel₀ (hα.pos j).ne', Real.rpow_one] at hpow
    refine hpow.trans_le (mul_le_mul_of_nonneg_right ?_ hN.le)
    exact rpow_inv_le_transferenceConst_right v α C N j

/-- **Weighted inhomogeneous transference**: if no nonzero integer pair `(q, p)` solves both
`weightedSupNorm v (A q - p) < C` and `weightedIntSupNorm α q < N`, then for every target
`b : Fin n → ℝ` there exists `(q, p)` such that
`weightedSupNorm v (A q - b - p) ≤ transferenceConst v α C N * C` and
`weightedIntSupNorm α q < transferenceConst v α C N * N`. -/
theorem exists_int_weightedSupNorm_sub_le_of_forall_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    (A : Matrix (Fin n) (Fin m) ℝ) {C N : ℝ} (hC : 0 < C) (hN : 0 < N)
    (hhom : ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), (q, p) ≠ (0, 0) →
      C ≤ weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) ∨
        N ≤ weightedIntSupNorm α q)
    (b : Fin n → ℝ) :
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
      weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)) ≤
          transferenceConst v α C N * C ∧
        weightedIntSupNorm α q < transferenceConst v α C N * N := by
  obtain ⟨_, q, p, h1, h2⟩ :=
    exists_int_weightedSupNorm_sub_lt_of_forall_ne_zero hn hm hv hα A hC hN hhom b
  exact ⟨q, p, h1.le, h2⟩

/-! ### Twisted Dirichlet transference corollary -/

/-- The Dirichlet transference constant
`c₂ = ((ε ^ (-n) + 1) / 2) ^ (min_{i,j} {v_i, α_j})⁻¹`, returning `1` when `n = 0` or `m = 0`. -/
noncomputable def dirichletTransferenceConst {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (ε : ℝ) : ℝ :=
  if hn : n = 0 then 1
  else if hm : m = 0 then 1
  else
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    let wmin : ℝ := min
      (Finset.univ.inf' Finset.univ_nonempty v)
      (Finset.univ.inf' Finset.univ_nonempty α)
    ((ε ^ (-(n : ℝ)) + 1) / 2) ^ wmin⁻¹

/-- Explicit defining formula for `dirichletTransferenceConst`. -/
theorem dirichletTransferenceConst_def {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ) (ε : ℝ) :
    dirichletTransferenceConst v α ε =
      if hn : n = 0 then 1
      else if hm : m = 0 then 1
      else
        let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
        let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
        let wmin : ℝ := min
          (Finset.univ.inf' Finset.univ_nonempty v)
          (Finset.univ.inf' Finset.univ_nonempty α)
        ((ε ^ (-(n : ℝ)) + 1) / 2) ^ wmin⁻¹ :=
  rfl

@[simp, grind =]
theorem dirichletTransferenceConst_zero_left {m : ℕ} (v : Fin 0 → ℝ) (α : Fin m → ℝ) (ε : ℝ) :
    dirichletTransferenceConst v α ε = 1 :=
  rfl

@[simp, grind =]
theorem dirichletTransferenceConst_zero_right {n : ℕ} (v : Fin n → ℝ) (α : Fin 0 → ℝ) (ε : ℝ) :
    dirichletTransferenceConst v α ε = 1 := by
  simp [dirichletTransferenceConst_def]

/-- In positive dimensions `1 ≤ n` and `1 ≤ m`, `dirichletTransferenceConst` equals
`((ε ^ (-n) + 1) / 2) ^ (min_{i,j} {v_i, α_j})⁻¹`. -/
theorem dirichletTransferenceConst_eq_rpow_min {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (v : Fin n → ℝ) (α : Fin m → ℝ) (ε : ℝ) :
    dirichletTransferenceConst v α ε =
      ((ε ^ (-(n : ℝ)) + 1) / 2) ^
        (min (Finset.univ.inf' Finset.univ_nonempty v)
          (Finset.univ.inf' Finset.univ_nonempty α))⁻¹ := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr inferInstance)
  have hm : m ≠ 0 := Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr inferInstance)
  simp only [dirichletTransferenceConst_def, hn, hm, ↓reduceDIte]

/-- For `0 < ε ≤ 1` and positive weights `v`, `α`, `1 ≤ dirichletTransferenceConst v α ε`. -/
theorem one_le_dirichletTransferenceConst {n m : ℕ} {v : Fin n → ℝ} {α : Fin m → ℝ}
    (hv : ∀ i, 0 < v i) (hα : ∀ j, 0 < α j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ dirichletTransferenceConst v α ε := by
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hm : m = 0
  · subst hm; simp
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
  rw [dirichletTransferenceConst_eq_rpow_min]
  have hεn : 1 ≤ ε ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg hε0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
      (Real.rpow_le_one hε0.le hε1 (Nat.cast_nonneg n))
  have hD : 1 ≤ (ε ^ (-(n : ℝ)) + 1) / 2 := by linarith
  have hwmin_pos : 0 < min (Finset.univ.inf' Finset.univ_nonempty v)
      (Finset.univ.inf' Finset.univ_nonempty α) :=
    lt_min ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hv i)
      ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hα j)
  exact Real.one_le_rpow hD (inv_pos.mpr hwmin_pos).le

/-- When `C = ε * 2 ^ (-ℓ * m / n)` and `N = 2 ^ ℓ` with `0 < ε ≤ 1`,
`dirichletTransferenceConst v α ε` coincides with `transferenceConst v α C N`. -/
theorem dirichletTransferenceConst_eq_transferenceConst {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : ∀ i, 0 < v i) (hα : ∀ j, 0 < α j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ℓ : ℕ) :
    dirichletTransferenceConst v α ε =
      transferenceConst v α (ε * (2 : ℝ) ^ (-((ℓ : ℝ) * m / n))) ((2 : ℝ) ^ ℓ) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hCN_eq :
      (ε * (2 : ℝ) ^ (-((ℓ : ℝ) * m / n))) ^ (-(n : ℝ)) * ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ)) =
        ε ^ (-(n : ℝ)) := by
    rw [Real.mul_rpow hε0.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_mul zero_le_two, mul_assoc,
      ← Real.rpow_add zero_lt_two]
    have hexp : -((ℓ : ℝ) * m / n) * -(n : ℝ) + (ℓ : ℝ) * -(m : ℝ) = 0 := by
      field_simp [hn0.ne']; ring
    rw [hexp, Real.rpow_zero, mul_one]
  have hεn : 1 ≤ ε ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg hε0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
      (Real.rpow_le_one hε0.le hε1 (Nat.cast_nonneg n))
  have hD : 1 ≤
      ((ε * (2 : ℝ) ^ (-((ℓ : ℝ) * m / n))) ^ (-(n : ℝ)) * ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ)) + 1) / 2 := by
    rw [hCN_eq]; linarith
  rw [transferenceConst_eq_rpow_min hn hm hv hα hD, hCN_eq, dirichletTransferenceConst_eq_rpow_min]

private lemma min_inf_le_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    min (Finset.univ.inf' Finset.univ_nonempty v)
      (Finset.univ.inf' Finset.univ_nonempty α) ≤ 1 := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (min_le_left _ _).trans ?_
  have hsum : (n : ℝ) * Finset.univ.inf' Finset.univ_nonempty v ≤ n := by
    calc (n : ℝ) * Finset.univ.inf' Finset.univ_nonempty v
        = ∑ _i : Fin n, Finset.univ.inf' Finset.univ_nonempty v := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ i : Fin n, v i := Finset.sum_le_sum fun i _ ↦ Finset.inf'_le v (Finset.mem_univ i)
      _ = n := hv.sum_eq
  exact (mul_le_iff_le_one_right hn0).mp (by simpa [mul_comm] using hsum)

/-- For positive weight vectors `v`, `α` with `1 ≤ n` and `1 ≤ m`, there exists a threshold
`ε₀ ∈ (0, 1]` such that `((ε ^ (-n) + 1) / 2) * ε ^ (v i) ≤ ε * dirichletTransferenceConst v α ε`
for every `ε ∈ (0, ε₀]` and every coordinate `i : Fin n`. -/
theorem exists_pos_le_one_dirichlet_threshold {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
        ((ε ^ (-(n : ℝ)) + 1) / 2) * ε ^ v i ≤ ε * dirichletTransferenceConst v α ε := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let αmin : ℝ := Finset.univ.inf' Finset.univ_nonempty α
  let wmin : ℝ := min vmin αmin
  have hwmin_pos : 0 < wmin := lt_min hv.inf_pos hα.inf_pos
  have hwmin_le_one : wmin ≤ 1 := min_inf_le_one hn hm hv
  rcases lt_or_eq_of_le hwmin_le_one with hwmin_lt | hwmin_eq
  · let δ : ℝ := (n : ℝ) / wmin + wmin - n - 1
    have hδ_eq : δ = ((n : ℝ) - wmin) * (1 - wmin) / wmin := by
      dsimp only [δ]
      field_simp [hwmin_pos.ne']
      ring
    have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hδ_pos : 0 < δ := by
      rw [hδ_eq]
      exact div_pos (mul_pos (by linarith) (by linarith)) hwmin_pos
    let ε₀ : ℝ := (2 : ℝ) ^ (-wmin⁻¹ / δ)
    have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos zero_lt_two _
    have hε₀_le : ε₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr hwmin_pos).le) hδ_pos.le)
    refine ⟨ε₀, hε₀_pos, hε₀_le, fun ε hε_pos hε_le i ↦ ?_⟩
    have hε_le_one : ε ≤ 1 := hε_le.trans hε₀_le
    have hεn : 1 ≤ ε ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg hε_pos.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hε_pos _)).mpr
        (Real.rpow_le_one hε_pos.le hε_le_one (Nat.cast_nonneg n))
    have hD_le : (ε ^ (-(n : ℝ)) + 1) / 2 ≤ ε ^ (-(n : ℝ)) := by linarith
    have hlhs : ((ε ^ (-(n : ℝ)) + 1) / 2) * ε ^ v i ≤ ε ^ (v i - n) := by
      calc ((ε ^ (-(n : ℝ)) + 1) / 2) * ε ^ v i
          ≤ ε ^ (-(n : ℝ)) * ε ^ v i :=
            mul_le_mul_of_nonneg_right hD_le (Real.rpow_nonneg hε_pos.le _)
        _ = ε ^ (v i - n) := by
            rw [← Real.rpow_add hε_pos]
            congr 1
            ring
    have hD_ge : (2 : ℝ)⁻¹ * ε ^ (-(n : ℝ)) ≤ (ε ^ (-(n : ℝ)) + 1) / 2 := by linarith
    have hrhs_pow :
        (2 : ℝ) ^ (-wmin⁻¹) * ε ^ (-(n : ℝ) / wmin) ≤ dirichletTransferenceConst v α ε := by
      rw [dirichletTransferenceConst_eq_rpow_min]
      have hpow := Real.rpow_le_rpow (by positivity) hD_ge (inv_pos.mpr hwmin_pos).le
      refine le_trans (le_of_eq ?_) hpow
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hε_pos.le _),
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hε_pos.le]
      congr 2
      ring
    have hrhs : (2 : ℝ) ^ (-wmin⁻¹) * ε ^ (1 - (n : ℝ) / wmin) ≤
        ε * dirichletTransferenceConst v α ε := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hrhs_pow hε_pos.le)
      calc (2 : ℝ) ^ (-wmin⁻¹) * ε ^ (1 - (n : ℝ) / wmin)
          = (2 : ℝ) ^ (-wmin⁻¹) * (ε ^ (1 : ℝ) * ε ^ (-(n : ℝ) / wmin)) := by
            rw [← Real.rpow_add hε_pos]
            congr 2
            ring
        _ = ε * ((2 : ℝ) ^ (-wmin⁻¹) * ε ^ (-(n : ℝ) / wmin)) := by
            rw [Real.rpow_one]; ring
    have hw_le_vi : wmin ≤ v i :=
      (min_le_left vmin αmin).trans (Finset.inf'_le v (Finset.mem_univ i))
    have hδ_le_exp : δ ≤ (n : ℝ) / wmin + v i - n - 1 := by dsimp only [δ]; linarith
    have hε_exp1 : ε ^ ((n : ℝ) / wmin + v i - n - 1) ≤ ε ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le_one hδ_le_exp
    have hε_exp2 : ε ^ δ ≤ (2 : ℝ) ^ (-wmin⁻¹) := by
      refine (Real.rpow_le_rpow hε_pos.le hε_le hδ_pos.le).trans_eq ?_
      dsimp only [ε₀]
      rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hδ_pos.ne']
    have hmid : ε ^ (v i - n) ≤ (2 : ℝ) ^ (-wmin⁻¹) * ε ^ (1 - (n : ℝ) / wmin) := by
      have hmul := mul_le_mul_of_nonneg_right (hε_exp1.trans hε_exp2)
        (Real.rpow_nonneg hε_pos.le (1 - (n : ℝ) / wmin))
      refine le_trans (le_of_eq ?_) hmul
      rw [← Real.rpow_add hε_pos]
      congr 1
      ring
    exact hlhs.trans (hmid.trans hrhs)
  · refine ⟨1, zero_lt_one, le_rfl, fun ε hε_pos hε_le i ↦ ?_⟩
    have hv_ge_one : ∀ j : Fin n, 1 ≤ v j := fun j ↦
      hwmin_eq.symm.trans_le ((min_le_left vmin αmin).trans (Finset.inf'_le v (Finset.mem_univ j)))
    have hv_sum_zero : ∑ j : Fin n, (v j - 1) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hv.sum_eq, sub_self]
    have hvi_eq : v i = 1 := by
      have hsub := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hv_ge_one j)).mp
        hv_sum_zero i (Finset.mem_univ i)
      linarith
    have hmin_eq : min (Finset.univ.inf' Finset.univ_nonempty v)
        (Finset.univ.inf' Finset.univ_nonempty α) = 1 := hwmin_eq
    rw [dirichletTransferenceConst_eq_rpow_min, hmin_eq, inv_one, Real.rpow_one, hvi_eq,
      Real.rpow_one, mul_comm]

/-- Given `0 < ε ≤ 1` and `ℓ ∈ returnLevelSet v α A ε`, every target `b : Fin n → ℝ` admits an
integer solution `(q, p)` to
`|(A q)_i - p_i - b_i| < ε * dirichletTransferenceConst v α ε * 2 ^ (-ℓ * v_i * m / n)` and
`|q|_α < dirichletTransferenceConst v α ε * 2 ^ ℓ`. -/
theorem twisted_dirichlet_of_mem_returnLevelSet {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    (A : Matrix (Fin n) (Fin m) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {ℓ : ℕ} (hℓ : ℓ ∈ returnLevelSet v α A ε) (b : Fin n → ℝ) :
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
      (∀ i : Fin n,
        |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i| <
          ε * dirichletTransferenceConst v α ε * (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n)))) ∧
      weightedIntSupNorm α q < dirichletTransferenceConst v α ε * (2 : ℝ) ^ ℓ := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c : Fin n → ℝ := fun i ↦ ε * (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n)))
  let r : Fin m → ℝ := fun j ↦ (2 : ℝ) ^ ((ℓ : ℝ) * α j)
  have hc (i : Fin n) : 0 < c i := mul_pos hε0 (Real.rpow_pos_of_pos zero_lt_two _)
  have hr (j : Fin m) : 0 < r j := Real.rpow_pos_of_pos zero_lt_two _
  have hc_le_one (i : Fin n) : c i ≤ 1 := by
    have hexp : -((ℓ : ℝ) * v i * ((m : ℝ) / n)) ≤ 0 := by
      have hpos : 0 ≤ (ℓ : ℝ) * v i * ((m : ℝ) / n) := by positivity [hv.nonneg i]
      linarith
    have hpow : (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two hexp
    simpa [c] using mul_le_mul hε1 hpow (Real.rpow_nonneg zero_le_two _) zero_le_one
  have hprod : (∏ i : Fin n, (c i)⁻¹) * (∏ j : Fin m, (r j)⁻¹) = ε ^ (-(n : ℝ)) := by
    have hc_prod : ∏ i : Fin n, (c i)⁻¹ =
        ε ^ (-(n : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) * m) := by
      have hinv (i : Fin n) : (c i)⁻¹ = ε⁻¹ * (2 : ℝ) ^ ((ℓ : ℝ) * v i * ((m : ℝ) / n)) := by
        dsimp only [c]
        rw [mul_inv, ← Real.rpow_neg zero_le_two, neg_neg]
      simp_rw [hinv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_sum_of_pos zero_lt_two]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_neg_one ε, ← Real.rpow_mul hε0.le, neg_one_mul]
      · congr 1
        calc ∑ i : Fin n, (ℓ : ℝ) * v i * ((m : ℝ) / n)
            = (ℓ : ℝ) * ((m : ℝ) / n) * ∑ i : Fin n, v i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (ℓ : ℝ) * ((m : ℝ) / n) * n := by rw [hv.sum_eq]
          _ = (ℓ : ℝ) * m := by field_simp [hn0.ne']
    have hr_prod : ∏ j : Fin m, (r j)⁻¹ = (2 : ℝ) ^ (-((ℓ : ℝ) * m)) := by
      have hinv (j : Fin m) : (r j)⁻¹ = (2 : ℝ) ^ (-((ℓ : ℝ) * α j)) := by
        dsimp only [r]
        rw [← Real.rpow_neg zero_le_two]
      simp_rw [hinv, ← Real.rpow_sum_of_pos zero_lt_two, Finset.sum_neg_distrib, ← Finset.mul_sum,
        hα.sum_eq]
    rw [hc_prod, hr_prod, mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel,
      Real.rpow_zero, mul_one]
  have hhom : ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), (q, p) ≠ (0, 0) →
      (∃ i : Fin n, c i ≤ |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)|) ∨
        (∃ j : Fin m, r j ≤ |(q j : ℝ)|) := by
    intro q p hqp
    by_cases hq0 : q = 0
    · left
      have hp0 : p ≠ 0 := fun hp ↦ hqp (Prod.ext hq0 hp)
      have hex : ∃ i : Fin n, p i ≠ 0 := by
        by_contra! hall
        exact hp0 (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, (hc_le_one i).trans ?_⟩
      have hq_real : (fun j : Fin m ↦ (q j : ℝ)) = 0 := by
        ext j; simp [hq0]
      have hp_ge : (1 : ℝ) ≤ |(p i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      simpa [hq_real] using hp_ge
    · have hq_pos : 0 < weightedIntSupNorm α q := (weightedIntSupNorm_pos_iff hα.pos).mpr hq0
      by_cases hq_ge : (2 : ℝ) ^ ℓ ≤ weightedIntSupNorm α q
      · right
        rw [weightedIntSupNorm_def, weightedSupNorm_eq_sup'] at hq_ge
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k : Fin m ↦ |(q k : ℝ)| ^ (α k)⁻¹)
        refine ⟨j, ?_⟩
        have hpow := Real.rpow_le_rpow (by positivity) (hj ▸ hq_ge) (hα.nonneg j)
        rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ (hα.pos j).ne', Real.rpow_one,
          ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_mul zero_le_two] at hpow
        exact hpow
      · left
        exact (mem_returnLevelSet_iff v α A ε ℓ).mp hℓ q p hq_pos (lt_of_not_ge hq_ge)
  obtain ⟨hCN, q, p, hqp_v, hqp_α⟩ :=
    exists_int_abs_mulVec_sub_lt_scaled hn hm A hc hr hhom b
  rw [hprod] at hCN hqp_v hqp_α
  let D : ℝ := (ε ^ (-(n : ℝ)) + 1) / 2
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  let wmin : ℝ := min
    (Finset.univ.inf' Finset.univ_nonempty v)
    (Finset.univ.inf' Finset.univ_nonempty α)
  have hwmin_pos : 0 < wmin := lt_min hv.inf_pos hα.inf_pos
  have hwmin_le_one : wmin ≤ 1 := min_inf_le_one hn hm hv
  have hc2_eq : dirichletTransferenceConst v α ε = D ^ wmin⁻¹ :=
    dirichletTransferenceConst_eq_rpow_min v α ε
  have hD_le_c2 : D ≤ dirichletTransferenceConst v α ε := by
    rw [hc2_eq]
    calc D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
      _ ≤ D ^ wmin⁻¹ :=
        Real.rpow_le_rpow_of_exponent_le hD ((one_le_inv₀ hwmin_pos).mpr hwmin_le_one)
  have hc2_ge_one : 1 ≤ dirichletTransferenceConst v α ε := hD.trans hD_le_c2
  refine ⟨q, p, fun i ↦ ?_, ?_⟩
  · have hi := hqp_v i
    rw [sub_right_comm]
    refine hi.trans_le ?_
    dsimp only [c]
    have hmul : D * (ε * (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n)))) =
        ε * D * (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n))) := by ring
    rw [hmul]
    gcongr
  · have hc2_pos : 0 < dirichletTransferenceConst v α ε := zero_lt_one.trans_le hc2_ge_one
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := pow_pos zero_lt_two ℓ
    rw [weightedIntSupNorm_lt_iff (mul_pos hc2_pos h2l_pos)]
    intro j
    have hj := hqp_α j
    have hpow := Real.rpow_lt_rpow (abs_nonneg _) hj (inv_pos.mpr (hα.pos j))
    rw [Real.mul_rpow hD_pos.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two,
      mul_assoc, mul_inv_cancel₀ (hα.pos j).ne', mul_one, Real.rpow_natCast] at hpow
    refine hpow.trans_le (mul_le_mul_of_nonneg_right ?_ h2l_pos.le)
    rw [hc2_eq]
    have hj_ge : wmin ≤ α j := (min_le_right _ _).trans (Finset.inf'_le α (Finset.mem_univ j))
    exact Real.rpow_le_rpow_of_exponent_le hD ((inv_le_inv₀ (hα.pos j) hwmin_pos).mpr hj_ge)

/-- If `A` is `(v, α)`-non-singular, then there exists `ε ∈ (0, 1]` satisfying the small-`ε`
comparison inequality `((ε ^ (-n) + 1) / 2) * ε ^ (v i) ≤ ε * dirichletTransferenceConst v α ε`
such that `returnLevelSet v α A ε` is infinite and every `ℓ ∈ returnLevelSet v α A ε` satisfies
the twisted Dirichlet inhomogeneous conclusion for all `b : Fin n → ℝ`. -/
theorem exists_returnLevelSet_infinite_dirichlet {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hnsing : ¬IsWeightedSingular v α A) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ i : Fin n,
        ((ε ^ (-(n : ℝ)) + 1) / 2) * ε ^ v i ≤ ε * dirichletTransferenceConst v α ε) ∧
      (returnLevelSet v α A ε).Infinite ∧
      ∀ ℓ ∈ returnLevelSet v α A ε, ∀ b : Fin n → ℝ,
        ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
          (∀ i : Fin n,
            |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i| <
              ε * dirichletTransferenceConst v α ε *
                (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n)))) ∧
          weightedIntSupNorm α q < dirichletTransferenceConst v α ε * (2 : ℝ) ^ ℓ := by
  rw [isWeightedSingular_iff_forall_finite_returnLevelSet hv.pos α A] at hnsing
  push Not at hnsing
  obtain ⟨ε₁, hε₁_pos, hε₁_inf⟩ := hnsing
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hthresh⟩ :=
    exists_pos_le_one_dirichlet_threshold hn hm hv hα
  let ε : ℝ := min ε₁ ε₀
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₀_pos
  have hε_le_one : ε ≤ 1 := (min_le_right ε₁ ε₀).trans hε₀_le
  have hε_bd := hthresh ε hε_pos (min_le_right ε₁ ε₀)
  have hε_inf : (returnLevelSet v α A ε).Infinite :=
    hε₁_inf.mono (returnLevelSet_anti v α A (min_le_left ε₁ ε₀))
  refine ⟨ε, hε_pos, hε_le_one, hε_bd, hε_inf,
    fun ℓ hℓ b ↦ twisted_dirichlet_of_mem_returnLevelSet hn hm hv hα A hε_pos hε_le_one hℓ b⟩

/-- **Twisted Dirichlet corollary**: if `A` is `(v, α)`-non-singular, then for every
`b : Fin n → ℝ` there exists `ε > 0` with `(returnLevelSet v α A ε).Infinite` such that for
all `ℓ ∈ returnLevelSet v α A ε`, there exists `(q, p)` with
`|(A q)_i - p_i - b_i| < ε * dirichletTransferenceConst v α ε * 2 ^ (-ℓ * v_i * m / n)` and
`|q|_α < dirichletTransferenceConst v α ε * 2 ^ ℓ`. -/
theorem twisted_dirichlet {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hnsing : ¬IsWeightedSingular v α A) (b : Fin n → ℝ) :
    ∃ ε > (0 : ℝ), (returnLevelSet v α A ε).Infinite ∧
      ∀ ℓ ∈ returnLevelSet v α A ε,
        ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
          (∀ i : Fin n,
            |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i| <
              ε * dirichletTransferenceConst v α ε *
                (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n)))) ∧
          weightedIntSupNorm α q < dirichletTransferenceConst v α ε * (2 : ℝ) ^ ℓ := by
  obtain ⟨ε, hε_pos, -, -, hε_inf, hdir⟩ :=
    exists_returnLevelSet_infinite_dirichlet hn hm hv hα hnsing
  exact ⟨ε, hε_pos, hε_inf, fun ℓ hℓ ↦ hdir ℓ hℓ b⟩

/-- For `1 < ε`, `returnLevelSet v α A ε` is finite whenever `1 ≤ n`, `1 ≤ m`, and `v`, `α` are
weight vectors. -/
theorem finite_returnLevelSet_of_one_lt {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    (A : Matrix (Fin n) (Fin m) ℝ) {ε : ℝ} (hε : 1 < ε) :
    (returnLevelSet v α A ε).Finite := by
  classical
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hε_pos : 0 < ε := zero_lt_one.trans hε
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  have hvmin : 0 < vmin := hv.inf_pos
  let η : ℝ := vmin * ((m : ℝ) / n)
  have hη : 0 < η := mul_pos hvmin (div_pos hm0 hn0)
  have htend : Filter.Tendsto (fun ℓ : ℕ ↦ ε * (2 : ℝ) ^ (-((ℓ : ℝ) * η)))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun ℓ : ℕ ↦ ((2 : ℝ) ^ (-η)) ^ ℓ) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hη))
    have hcongr : (fun ℓ : ℕ ↦ ε * (2 : ℝ) ^ (-((ℓ : ℝ) * η))) =
        fun ℓ : ℕ ↦ ε * ((2 : ℝ) ^ (-η)) ^ ℓ := by
      ext ℓ
      congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-η)) ℓ, ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    rw [hcongr]
    simpa using hpow.const_mul ε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  refine (Finset.finite_toSet (Finset.range K)).subset fun ℓ hℓ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hKℓ
  let c : Fin n → ℝ := fun i ↦ ε * (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n)))
  let r : Fin m → ℝ := fun j ↦ (2 : ℝ) ^ ((ℓ : ℝ) * α j)
  have hc (i : Fin n) : 0 < c i := mul_pos hε_pos (Real.rpow_pos_of_pos zero_lt_two _)
  have hr (j : Fin m) : 0 < r j := Real.rpow_pos_of_pos zero_lt_two _
  have hc_lt_one (i : Fin n) : c i < 1 := by
    have hvi : vmin ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
    have hexp : -((ℓ : ℝ) * v i * ((m : ℝ) / n)) ≤ -((ℓ : ℝ) * η) := by
      dsimp only [η]
      have hnonneg : 0 ≤ (ℓ : ℝ) * ((m : ℝ) / n) := by positivity
      nlinarith
    have hle : c i ≤ ε * (2 : ℝ) ^ (-((ℓ : ℝ) * η)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hexp) hε_pos.le
    exact hle.trans_lt (hK ℓ hKℓ)
  let D₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (c i)⁻¹
  let D₂ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j ↦ (r j)⁻¹
  let M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (-D₁) (D₁ * A) 0 D₂
  have hM_mul (u : Fin n ⊕ Fin m → ℝ) :
      (∀ i : Fin n, (M *ᵥ u) (Sum.inl i) =
        (c i)⁻¹ * ((A *ᵥ (fun j ↦ u (Sum.inr j))) i - u (Sum.inl i))) ∧
      (∀ j : Fin m, (M *ᵥ u) (Sum.inr j) = (r j)⁻¹ * u (Sum.inr j)) := by
    constructor
    · intro i
      simp only [M, D₁, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, Matrix.neg_mulVec,
        Pi.neg_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Function.comp_def]
      ring
    · intro j
      simp only [M, D₂, Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.zero_mulVec, zero_add,
        Matrix.mulVec_diagonal, Function.comp_apply]
  have hprod : (∏ i : Fin n, (c i)⁻¹) * (∏ j : Fin m, (r j)⁻¹) = ε ^ (-(n : ℝ)) := by
    have hc_prod : ∏ i : Fin n, (c i)⁻¹ = ε ^ (-(n : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) * m) := by
      have hinv (i : Fin n) : (c i)⁻¹ = ε⁻¹ * (2 : ℝ) ^ ((ℓ : ℝ) * v i * ((m : ℝ) / n)) := by
        dsimp only [c]
        rw [mul_inv, ← Real.rpow_neg zero_le_two, neg_neg]
      simp_rw [hinv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_sum_of_pos zero_lt_two]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_neg_one ε, ← Real.rpow_mul hε_pos.le, neg_one_mul]
      · congr 1
        calc ∑ i : Fin n, (ℓ : ℝ) * v i * ((m : ℝ) / n)
            = (ℓ : ℝ) * ((m : ℝ) / n) * ∑ i : Fin n, v i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (ℓ : ℝ) * ((m : ℝ) / n) * n := by rw [hv.sum_eq]
          _ = (ℓ : ℝ) * m := by field_simp [hn0.ne']
    have hr_prod : ∏ j : Fin m, (r j)⁻¹ = (2 : ℝ) ^ (-((ℓ : ℝ) * m)) := by
      have hinv (j : Fin m) : (r j)⁻¹ = (2 : ℝ) ^ (-((ℓ : ℝ) * α j)) := by
        dsimp only [r]
        rw [← Real.rpow_neg zero_le_two]
      simp_rw [hinv, ← Real.rpow_sum_of_pos zero_lt_two, Finset.sum_neg_distrib, ← Finset.mul_sum,
        hα.sum_eq]
    rw [hc_prod, hr_prod, mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel,
      Real.rpow_zero, mul_one]
  have hdet_abs : |M.det| = ε ^ (-(n : ℝ)) := by
    have hdet_eq : M.det = (-D₁).det * D₂.det := Matrix.det_fromBlocks_zero₂₁ (-D₁) (D₁ * A) D₂
    have hD1 : (-D₁).det = ∏ i : Fin n, -(c i)⁻¹ := by
      have hneg : -D₁ = Matrix.diagonal fun i ↦ -(c i)⁻¹ := by
        ext i j
        by_cases hij : i = j <;> simp [D₁, hij]
      rw [hneg, Matrix.det_diagonal]
    have hD2 : D₂.det = ∏ j : Fin m, (r j)⁻¹ := Matrix.det_diagonal
    rw [hdet_eq, hD1, hD2, abs_mul, Finset.abs_prod, Finset.abs_prod, ← hprod]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [abs_neg, abs_of_pos (inv_pos.mpr (hc i))]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [abs_of_pos (inv_pos.mpr (hr j))]
  have hdet_ne : M.det ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hdet_abs
    exact (Real.rpow_pos_of_pos hε_pos (-(n : ℝ))).ne hdet_abs
  have hdet_lt_one : |M.det| < 1 := by
    rw [hdet_abs, Real.rpow_neg hε_pos.le, Real.rpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hε (Nat.ne_of_gt hn))
  have hex_hom : ∃ u : Fin n ⊕ Fin m → ℤ, u ≠ 0 ∧
      ∀ x : Fin n ⊕ Fin m, |(M *ᵥ (fun y ↦ (u y : ℝ))) x| < 1 := by
    by_contra! hall
    exact hdet_lt_one.not_ge (Matrix.one_le_abs_det_of_forall_int_ne_zero M hdet_ne hall)
  obtain ⟨u, hu_ne, hu_lt⟩ := hex_hom
  let q : Fin m → ℤ := fun j ↦ u (Sum.inr j)
  let p : Fin n → ℤ := fun i ↦ u (Sum.inl i)
  have hp_lt : ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| < c i := by
    intro i
    have hi := hu_lt (Sum.inl i)
    rw [(hM_mul (fun y ↦ (u y : ℝ))).1 i, abs_mul, abs_of_pos (inv_pos.mpr (hc i)),
      inv_mul_lt_iff₀ (hc i), mul_one] at hi
    exact hi
  have hq_lt : ∀ j : Fin m, |(q j : ℝ)| < r j := by
    intro j
    have hj := hu_lt (Sum.inr j)
    rw [(hM_mul (fun y ↦ (u y : ℝ))).2 j, abs_mul, abs_of_pos (inv_pos.mpr (hr j)),
      inv_mul_lt_iff₀ (hr j), mul_one] at hj
    exact hj
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hp_ne : p ≠ 0 := fun hp0 ↦ hu_ne <| funext fun x ↦ by
      rcases x with i | j
      · exact congrFun hp0 i
      · exact congrFun hq0 j
    obtain ⟨i, hi⟩ : ∃ i : Fin n, p i ≠ 0 := by
      by_contra! hall
      exact hp_ne (funext hall)
    have hq_real : (fun j : Fin m ↦ (q j : ℝ)) = 0 := by ext j; simp [hq0]
    have hp_ge : (1 : ℝ) ≤ |(p i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    have hpi := hp_lt i
    rw [hq_real, Matrix.mulVec_zero, Pi.zero_apply, zero_sub, abs_neg] at hpi
    linarith [hc_lt_one i]
  have hq0 : 0 < weightedIntSupNorm α q := (weightedIntSupNorm_pos_iff hα.pos).mpr hq_ne
  have hql : weightedIntSupNorm α q < (2 : ℝ) ^ ℓ := by
    rw [weightedIntSupNorm_lt_iff (pow_pos zero_lt_two ℓ)]
    intro j
    have hpow := Real.rpow_lt_rpow (abs_nonneg _) (hq_lt j) (inv_pos.mpr (hα.pos j))
    rwa [← Real.rpow_mul zero_le_two, mul_assoc, mul_inv_cancel₀ (hα.pos j).ne', mul_one,
      Real.rpow_natCast] at hpow
  exact hℓ ⟨q, p, hq0, hql, hp_lt⟩

/-! ### Non-singular density, Kronecker criterion, and Weyl equidistribution -/

/-- If `A` is `(v, α)`-non-singular, then `{A q mod 1 : q ∈ ℤ^m}` is dense in `[0, 1]^n`:
every target `b : Fin n → ℝ` can be approximated within arbitrary precision `δ > 0`. -/
theorem approx_of_not_isWeightedSingular {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hnsing : ¬IsWeightedSingular v α A)
    (b : Fin n → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
      ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) - b i| < δ := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨ε, hε_pos, hε_le, -, hε_inf, hdir⟩ :=
    exists_returnLevelSet_infinite_dirichlet hn hm hv hα hnsing
  let c₂ : ℝ := dirichletTransferenceConst v α ε
  have hc₂_ge_one : 1 ≤ c₂ := one_le_dirichletTransferenceConst hv.pos hα.pos hε_pos hε_le
  let R : ℝ := ε * c₂
  have hR_pos : 0 < R := mul_pos hε_pos (zero_lt_one.trans_le hc₂_ge_one)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let η : ℝ := vmin * ((m : ℝ) / n)
  have hη_pos : 0 < η := mul_pos hv.inf_pos (div_pos hm0 hn0)
  obtain ⟨K, hK⟩ := exists_nat_ge (R / δ)
  have hK_lt : R / δ < (2 : ℝ) ^ K := by
    have hpow : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    exact hK.trans_lt hpow
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_ge ((K : ℝ) / η)
  obtain ⟨ℓ, hℓ_mem, hℓ_gt⟩ := hε_inf.exists_gt ℓ₀
  obtain ⟨q, p, hqp, -⟩ := hdir ℓ hℓ_mem b
  refine ⟨q, p, fun i ↦ (hqp i).trans ?_⟩
  have hK_le : (K : ℝ) ≤ (ℓ : ℝ) * v i * ((m : ℝ) / n) := by
    have hK_le_eta : (K : ℝ) ≤ (ℓ₀ : ℝ) * η := (div_le_iff₀ hη_pos).mp hℓ₀
    have hℓ_le : (ℓ₀ : ℝ) ≤ ℓ := by exact_mod_cast hℓ_gt.le
    have hvi : vmin ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
    calc (K : ℝ) ≤ (ℓ₀ : ℝ) * η := hK_le_eta
      _ ≤ (ℓ : ℝ) * η := mul_le_mul_of_nonneg_right hℓ_le hη_pos.le
      _ = (ℓ : ℝ) * vmin * ((m : ℝ) / n) := by dsimp [η]; ring
      _ ≤ (ℓ : ℝ) * v i * ((m : ℝ) / n) := by gcongr
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos zero_lt_two K
  have hpow_le : (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n))) ≤ ((2 : ℝ) ^ K)⁻¹ := by
    rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hK_le)
  have hinv_lt : ((2 : ℝ) ^ K)⁻¹ < δ / R := by
    rw [← inv_div R δ]
    exact (inv_lt_inv₀ h2K_pos (div_pos hR_pos hδ)).mpr hK_lt
  calc R * (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n)))
      ≤ R * ((2 : ℝ) ^ K)⁻¹ := mul_le_mul_of_nonneg_left hpow_le hR_pos.le
    _ < R * (δ / R) := mul_lt_mul_of_pos_left hinv_lt hR_pos
    _ = δ := mul_div_cancel₀ δ hR_pos.ne'

/-- **Kronecker / transpose criterion for non-singular matrices**: if `A` is
`(v, α)`-non-singular, then for every nonzero `k : Fin n → ℤ`, the transposed vector `Aᵀ k` has
at least one non-integer entry. -/
theorem transpose_mulVec_notMem_int_of_not_isWeightedSingular {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    (A : Matrix (Fin n) (Fin m) ℝ) (hnsing : ¬IsWeightedSingular v α A) :
    ∀ k : Fin n → ℤ, k ≠ 0 →
      ∃ j : Fin m, ¬∃ z : ℤ, (Aᵀ *ᵥ (fun i ↦ (k i : ℝ))) j = (z : ℝ) :=
  transpose_mulVec_notMem_int_of_approx A (approx_of_not_isWeightedSingular hn hm hv hα hnsing)

/-- **Weighted multivariate Weyl equidistribution for non-singular matrices** (normalized by
`(weightedIntBall α N).card`): if `A` is `(v, α)`-non-singular, then for every open ball
`Metric.ball x₀ r ⊆ [0, 1]^n`, the proportion of `q ∈ weightedIntBall α N` with
`fractVec (A q) ∈ Metric.ball x₀ r` converges to `volume.real (Metric.ball x₀ r)` as `N → ∞`. -/
theorem tendsto_card_fractVec_mulVec_mem_ball_div_card_of_not_isWeightedSingular {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {v : Fin n → ℝ} {α : Fin m → ℝ}
    (hv : IsWeightVec v) (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    (hnsing : ¬IsWeightedSingular v α A)
    {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball x₀ r ⊆ Set.Icc (0 : Fin n → ℝ) 1) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((@Finset.filter _ (fun q : Fin m → ℤ ↦
          fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r)
          (Classical.decPred _) (weightedIntBall α N)).card : ℝ) /
          ((weightedIntBall α N).card : ℝ)))
      Filter.atTop (nhds (volume.real (Metric.ball x₀ r))) :=
  tendsto_card_fractVec_mulVec_mem_ball_div_card hα A
    (transpose_mulVec_notMem_int_of_not_isWeightedSingular hn hm hv hα A hnsing) hr hB_sub

/-- **Weighted multivariate Weyl equidistribution for non-singular matrices** (normalized by
`2^m * N^m`): if `A` is `(v, α)`-non-singular, then for every open ball
`Metric.ball x₀ r ⊆ [0, 1]^n`, `#({q ∈ weightedIntBall α N : fractVec (A q) ∈ B}) / (2^m * N^m)`
converges to `volume.real (Metric.ball x₀ r)` as `N → ∞`. -/
theorem tendsto_card_fractVec_mulVec_mem_ball_div_two_pow_of_not_isWeightedSingular {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {v : Fin n → ℝ} {α : Fin m → ℝ}
    (hv : IsWeightVec v) (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    (hnsing : ¬IsWeightedSingular v α A)
    {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hB_sub : Metric.ball x₀ r ⊆ Set.Icc (0 : Fin n → ℝ) 1) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((@Finset.filter _ (fun q : Fin m → ℤ ↦
          fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r)
          (Classical.decPred _) (weightedIntBall α N)).card : ℝ) /
          ((2 : ℝ) ^ m * N ^ m)))
      Filter.atTop (nhds (volume.real (Metric.ball x₀ r))) :=
  tendsto_card_fractVec_mulVec_mem_ball_div_two_pow hα A
    (transpose_mulVec_notMem_int_of_not_isWeightedSingular hn hm hv hα A hnsing) hr hB_sub

/-! ### Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for `exists_returnLevelSet_infinite_dirichlet`: on
`A = Matrix.diagonal (fun _ : Fin 2 ↦ √2)` with equal weights `![1, 1]`, there exists
`ε ∈ (0, 1]` with infinite return level set satisfying the twisted Dirichlet conclusion. -/
theorem exists_returnLevelSet_infinite_dirichlet_sqrt_two_diag_finTwo :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ i : Fin 2,
        ((ε ^ (-(2 : ℝ)) + 1) / 2) * ε ^ ((![1, 1] : Fin 2 → ℝ) i) ≤
          ε * dirichletTransferenceConst (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) ε) ∧
      (returnLevelSet (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)
        (Matrix.diagonal (fun _ : Fin 2 ↦ √2)) ε).Infinite ∧
      ∀ ℓ ∈ returnLevelSet (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)
        (Matrix.diagonal (fun _ : Fin 2 ↦ √2)) ε, ∀ b : Fin 2 → ℝ,
        ∃ (q : Fin 2 → ℤ) (p : Fin 2 → ℤ),
          (∀ i : Fin 2,
            |(Matrix.diagonal (fun _ : Fin 2 ↦ √2) *ᵥ (fun j ↦ (q j : ℝ))) i -
                (p i : ℝ) - b i| <
              ε * dirichletTransferenceConst (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) ε *
                (2 : ℝ) ^ (-((ℓ : ℝ) * (![1, 1] : Fin 2 → ℝ) i * ((2 : ℝ) / 2)))) ∧
          weightedIntSupNorm (![1, 1] : Fin 2 → ℝ) q <
            dirichletTransferenceConst (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) ε *
              (2 : ℝ) ^ ℓ := by
  have h11 : IsWeightVec (![1, 1] : Fin 2 → ℝ) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  simpa using exists_returnLevelSet_infinite_dirichlet (by decide) (by decide) h11 h11
    not_isWeightedSingular_sqrt_two_diag_finTwo

/-- Non-vacuity witness for weighted Weyl equidistribution from non-singularity: on
`A = Matrix.diagonal (fun _ : Fin 2 ↦ √2)` with weights `![1, 1]`, the proportion of lattice
points `q ∈ weightedIntBall ![1, 1] N` with
`fractVec (A q) ∈ Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)` converges to `1 / 4`. -/
theorem tendsto_fractVec_sqrt_two_diag_div_card_of_not_isWeightedSingular :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((@Finset.filter _ (fun q : Fin 2 → ℤ ↦
          fractVec (Matrix.diagonal (fun _ : Fin 2 ↦ √2) *ᵥ (fun j ↦ (q j : ℝ))) ∈
            Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4))
          (Classical.decPred _) (weightedIntBall (![1, 1] : Fin 2 → ℝ) N)).card : ℝ) /
          ((weightedIntBall (![1, 1] : Fin 2 → ℝ) N).card : ℝ)))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have h11 : IsWeightVec (![1, 1] : Fin 2 → ℝ) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  have hB_sub : Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) ⊆
      Set.Icc (0 : Fin 2 → ℝ) 1 := fun y hy ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)] at hy
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · have hi := abs_lt.mp (by simpa [Real.dist_eq] using hy i)
        simp only [Pi.zero_apply, Pi.one_apply]; linarith [hi.1, hi.2]
  have hvol : volume.real (Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)) = (1 / 4 : ℝ) := by
    rw [measureReal_def, Real.volume_pi_ball _ (by norm_num : (0 : ℝ) < 1 / 4),
      ENNReal.toReal_ofReal (by norm_num), Fintype.card_fin]
    norm_num
  simpa only [hvol] using
    tendsto_card_fractVec_mulVec_mem_ball_div_card_of_not_isWeightedSingular
      (by decide) (by decide) h11 h11 (Matrix.diagonal (fun _ : Fin 2 ↦ √2))
      not_isWeightedSingular_sqrt_two_diag_finTwo (by norm_num : (0 : ℝ) < 1 / 4) hB_sub

end Papers.arxiv_2307_13210
