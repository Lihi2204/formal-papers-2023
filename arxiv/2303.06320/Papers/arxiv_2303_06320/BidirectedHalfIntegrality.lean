module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.BidirectedMatrix

/-!
# Half-Integrality of Bidirected Standard-Form Linear Programs

This module proves the Appa–Kotnyek half-integrality theorem for standard-form linear programs
$\min \{ \langle c, x \rangle \mid A x = b,\; x \ge 0 \}$ whose constraint matrix
$A \in \mathbb{Z}^{m \times n}$ has columnwise $\ell^1$ norm at most $2$ (`IsBidirectedMatrix`),
together with integral data $b \in \mathbb{Z}^m$ and $c \in \mathbb{Z}^n$ (or $c \in \mathbb{R}^n$):

1. **Bidirected standard-form LP half-integrality**:
   `exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix_real` and
   `exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix`, proved by taking a support-minimal
   optimal solution and extracting a nonsingular square bidirected submatrix.
2. **Sharpness and rectangular witnesses**: `oddCycleMatrix` (`Fin 3 × Fin 3` half-integral unique
   optimum `(1/2, 1/2, 1/2)` outside `intPoints (Fin 3)`), `rectBidirectedMatrix`
   (`Fin 2 × Fin 3` rectangular witness with `m ≠ n`), and `nonBidirectedFin3x2Matrix`
   (`Fin 3 × Fin 2` negative witness).

## Main declarations

- `Papers.arxiv_2303_06320.exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix_real`,
  `Papers.arxiv_2303_06320.exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix`.
- `Papers.arxiv_2303_06320.oddCycleMatrix`,
  `Papers.arxiv_2303_06320.isBidirectedMatrix_oddCycleMatrix`,
  `Papers.arxiv_2303_06320.half_isHalfIntegralVec_fin_three`,
  `Papers.arxiv_2303_06320.third_not_isHalfIntegralVec_fin_three`,
  `Papers.arxiv_2303_06320.oddCycle_unique_isPrimalOptimal`,
  `Papers.arxiv_2303_06320.rectBidirectedMatrix`,
  `Papers.arxiv_2303_06320.isBidirectedMatrix_rectBidirectedMatrix`,
  `Papers.arxiv_2303_06320.rectBidirected_exists_halfIntegral_isPrimalOptimal`,
  `Papers.arxiv_2303_06320.nonBidirectedFin3x2Matrix`,
  `Papers.arxiv_2303_06320.not_isBidirectedMatrix_nonBidirectedFin3x2Matrix`.

## Source correspondence

- `arxiv.tex` (`arXiv:2303.06320v1`), Section 3.2
  (`\label{subsec:a=>c}`, lines 717–725), formalizing the cited bidirected LP half-integrality
  result of Appa and Kotnyek (*Networks* 47(4), 2006, Theorem 20) used to deduce statement `(iii)`.

## Formalization notes

- In `arxiv.tex` (`arXiv:2303.06320v1`), Section 3.2
  (`arxiv.tex:719`) writes the columnwise $\ell^1$ condition for
  $A = (a_{ij}) \in \mathbb{Z}^{m \times n}$ as $\sum_{i=1}^n |a_{ij}| \le 2$, with upper
  summation index $n$ instead of the row count $m$. Since $i$ indexes the $m$ rows of $A$, the
  intended condition is $\sum_{i=1}^m |a_{ij}| \le 2$ (`IsBidirectedMatrix`).
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open scoped Matrix

/-! ### Support-minimal optimal solutions of bidirected standard-form LPs -/

section StandardFormLP

/-- Given a support-minimal primal optimal solution `xStar`, the columns of `A` indexed by
`S := {j // xStar j ≠ 0}` have injective `mulVec` over `ℝ`. -/
private lemma mulVec_injective_on_support_of_minimal {m n : Type*} [Fintype n]
    (A_ℝ : Matrix m n ℝ) (b_ℝ : m → ℝ) (c : n → ℝ) (xStar : n → ℝ)
    (hxStar : LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c xStar)
    (hmin : ∀ x', LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c x' →
      (∀ j, xStar j = 0 → x' j = 0) → ∀ j, xStar j ≠ 0 → x' j ≠ 0) :
    Function.Injective
      ((A_ℝ.submatrix id (Subtype.val : {j : n // xStar j ≠ 0} → n))).mulVec := by
  classical
  let S := {j : n // xStar j ≠ 0}
  let M_ℝ : Matrix m S ℝ := A_ℝ.submatrix id Subtype.val
  intro u v huv
  let w : S → ℝ := u - v
  have hw_mul : M_ℝ *ᵥ w = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  by_contra hne
  have hw_ne : w ≠ 0 := fun h ↦ hne (sub_eq_zero.mp h)
  let wHat : n → ℝ := fun j ↦ if h : xStar j ≠ 0 then w ⟨j, h⟩ else 0
  have hwHat_zero : ∀ j, xStar j = 0 → wHat j = 0 := fun j hj ↦ by
    simp [wHat, hj]
  have hAx_wHat : A_ℝ *ᵥ wHat = 0 := by
    ext i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun j : n ↦ xStar j ≠ 0)
      (fun j ↦ A_ℝ i j * wHat j)
    rw [← hsplit]
    have h1 : (∑ j : S, A_ℝ i j.1 * wHat j.1) = 0 := by
      have hmi : (M_ℝ *ᵥ w) i = 0 := by simpa using congrFun hw_mul i
      calc ∑ j : S, A_ℝ i j.1 * wHat j.1
          = (M_ℝ *ᵥ w) i := by
            simp only [M_ℝ, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp [wHat, s.2]
        _ = 0 := hmi
    have h2 : (∑ j : {j : n // ¬ xStar j ≠ 0}, A_ℝ i j.1 * wHat j.1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [wHat, j.2]
    rw [h1, h2, add_zero]
  have hx_pos : ∀ s : S, 0 < xStar s.1 := fun s ↦
    lt_of_le_of_ne (hxStar.isPrimalFeasible.nonneg s.1) (Ne.symm s.2)
  have hcw_zero : c ⬝ᵥ wHat = 0 := by
    let bound : ℝ := 1 + ∑ s : S, |w s| / xStar s.1
    have hbound_pos : 0 < bound := by
      have hsum_nonneg : 0 ≤ ∑ s : S, |w s| / xStar s.1 :=
        Finset.sum_nonneg fun s _ ↦ div_nonneg (abs_nonneg _) (hx_pos s).le
      linarith
    let ε : ℝ := 1 / bound
    have hε_pos : 0 < ε := div_pos zero_lt_one hbound_pos
    have hε_step : ∀ j : n, ε * |wHat j| ≤ xStar j := by
      intro j
      by_cases hj : xStar j ≠ 0
      · let s : S := ⟨j, hj⟩
        have hs_le : |w s| / xStar s.1 ≤ bound := by
          have hmem : |w s| / xStar s.1 ≤ ∑ t : S, |w t| / xStar t.1 :=
            Finset.single_le_sum (fun t _ ↦ div_nonneg (abs_nonneg _) (hx_pos t).le)
              (Finset.mem_univ s)
          linarith
        have hw_abs : |wHat j| = |w s| := by simp [wHat, hj, s]
        rw [hw_abs, show ε * |w s| = |w s| / bound by ring]
        exact (div_le_iff₀ hbound_pos).mpr
          ((div_le_iff₀ (hx_pos s)).mp hs_le |>.trans (le_of_eq (mul_comm _ _)))
      · have hj0 : xStar j = 0 := not_not.mp hj
        simp [hj0, hwHat_zero j hj0]
    have hfeas_plus : LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ (xStar + ε • wHat) := by
      refine ⟨?_, fun j ↦ ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxStar.isPrimalFeasible.mulVec_eq, hAx_wHat,
          smul_zero, add_zero]
      · have hle := hε_step j
        have hneg : ε * (-wHat j) ≤ ε * |wHat j| :=
          mul_le_mul_of_nonneg_left (neg_le_abs (wHat j)) hε_pos.le
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    have hfeas_minus : LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ (xStar - ε • wHat) := by
      refine ⟨?_, fun j ↦ ?_⟩
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hxStar.isPrimalFeasible.mulVec_eq, hAx_wHat,
          smul_zero, sub_zero]
      · have hle := hε_step j
        have hpos : ε * wHat j ≤ ε * |wHat j| :=
          mul_le_mul_of_nonneg_left (le_abs_self (wHat j)) hε_pos.le
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    have hopt_plus := hxStar.le_dotProduct hfeas_plus
    have hopt_minus := hxStar.le_dotProduct hfeas_minus
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hopt_plus
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hopt_minus
    nlinarith
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hw_ne
  let w' : n → ℝ := if 0 < wHat s₀.1 then -wHat else wHat
  have hw'_neg : w' s₀.1 < 0 := by
    have hs₀_ne : wHat s₀.1 ≠ 0 := by simpa [wHat, s₀.2] using hs₀
    by_cases hpos : 0 < wHat s₀.1
    · simp [w', hpos]
    · simp only [w', hpos, ↓reduceIte]
      exact lt_of_le_of_ne (not_lt.mp hpos) hs₀_ne
  have hw'_zero : ∀ j, xStar j = 0 → w' j = 0 := fun j hj ↦ by
    by_cases hpos : 0 < wHat s₀.1 <;> simp [w', hpos, hwHat_zero j hj]
  have hAx_w' : A_ℝ *ᵥ w' = 0 := by
    by_cases hpos : 0 < wHat s₀.1
    · simp [w', hpos, Matrix.mulVec_neg, hAx_wHat]
    · simp [w', hpos, hAx_wHat]
  have hcw'_zero : c ⬝ᵥ w' = 0 := by
    by_cases hpos : 0 < wHat s₀.1
    · simp [w', hpos, dotProduct_neg, hcw_zero]
    · simp [w', hpos, hcw_zero]
  let T : Finset n := Finset.univ.filter fun j ↦ w' j < 0
  have hT_ne : T.Nonempty := ⟨s₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'_neg⟩⟩
  obtain ⟨j₁, hj₁_mem, hj₁_min⟩ := Finset.exists_min_image T (fun j ↦ xStar j / (-w' j)) hT_ne
  have hj₁_neg : w' j₁ < 0 := (Finset.mem_filter.mp hj₁_mem).2
  have hj₁_supp : xStar j₁ ≠ 0 := fun hj0 ↦ by
    have h0 := hw'_zero j₁ hj0
    linarith
  have hj₁_pos : 0 < xStar j₁ :=
    lt_of_le_of_ne (hxStar.isPrimalFeasible.nonneg j₁) hj₁_supp.symm
  let t : ℝ := xStar j₁ / (-w' j₁)
  have ht_pos : 0 < t := div_pos hj₁_pos (neg_pos.mpr hj₁_neg)
  let x' : n → ℝ := xStar + t • w'
  have hx'_feas : LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ x' := by
    refine ⟨?_, fun j ↦ ?_⟩
    · simp only [x', Matrix.mulVec_add, Matrix.mulVec_smul, hxStar.isPrimalFeasible.mulVec_eq,
        hAx_w', smul_zero, add_zero]
    · by_cases hj : w' j < 0
      · have hj_mem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hle := hj₁_min j hj_mem
        have hpos_neg : 0 < -w' j := neg_pos.mpr hj
        have hmul : t * (-w' j) ≤ xStar j := (le_div_iff₀ hpos_neg).mp hle
        simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · have hwj_nonneg : 0 ≤ w' j := not_lt.mp hj
        simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (hxStar.isPrimalFeasible.nonneg j) (mul_nonneg ht_pos.le hwj_nonneg)
  have hx'_opt : LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c x' := by
    refine ⟨hx'_feas, fun y hy ↦ ?_⟩
    have hobj : c ⬝ᵥ x' = c ⬝ᵥ xStar := by
      simp [x', dotProduct_add, dotProduct_smul, smul_eq_mul, hcw'_zero]
    rw [hobj]
    exact hxStar.le_dotProduct hy
  have hx'_supp : ∀ j, xStar j = 0 → x' j = 0 := fun j hj0 ↦ by
    simp [x', hj0, hw'_zero j hj0]
  have hx'_j1 : x' j₁ = 0 := by
    simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
    have hne0 : w' j₁ ≠ 0 := hj₁_neg.ne
    field_simp
    ring
  exact hmin x' hx'_opt hx'_supp j₁ hj₁_supp hx'_j1

/-- From a tall matrix `M_ℝ : Matrix m S ℝ` with injective `mulVec`, extract an injective row
index map `f : S → m` such that `(M_ℝ.submatrix f id).mulVec` is injective. -/
private lemma exists_injective_row_submatrix_injective {m S : Type*} [Finite m] [Fintype S]
    {M_ℝ : Matrix m S ℝ} (hM : Function.Injective M_ℝ.mulVec) :
    ∃ f : S → m, Function.Injective f ∧ Function.Injective (M_ℝ.submatrix f id).mulVec := by
  classical
  let _ := Fintype.ofFinite m
  let v : m → (S → ℝ) := fun i ↦ M_ℝ i
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_contra hlt
    obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt) inferInstance
    let w : S → ℝ := fun s ↦ φ (Pi.single s 1)
    have hdot (u : S → ℝ) : u ⬝ᵥ w = φ u := by
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul]
    have hw0 : M_ℝ *ᵥ w = 0 := by
      ext i
      change M_ℝ i ⬝ᵥ w = 0
      rw [hdot (M_ℝ i)]
      have hmem : v i ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
      exact (Submodule.mem_bot ℝ).mp (hφ_bot ▸ Submodule.mem_map_of_mem hmem)
    have hw_zero : w = 0 := hM (hw0.trans (Matrix.mulVec_zero M_ℝ).symm)
    refine hφ_ne (LinearMap.ext fun u ↦ ?_)
    rw [LinearMap.zero_apply, ← hdot u, hw_zero, dotProduct_zero]
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ v
  rw [hspan_v] at hspan_a
  have hfin_k : Finite κ := Finite.of_injective a ha_inj
  let _ := Fintype.ofFinite κ
  let b_κ : Module.Basis κ ℝ (S → ℝ) := Module.Basis.mk hli_a hspan_a.ge
  have hcard : Fintype.card S = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun ℝ S), Module.finrank_eq_card_basis b_κ]
  let e : S ≃ κ := Fintype.equivOfCardEq hcard
  let b_S : Module.Basis S ℝ (S → ℝ) := b_κ.reindex e.symm
  let f : S → m := fun s ↦ a (e s)
  have hf_inj : Function.Injective f := ha_inj.comp e.injective
  have hb_S_apply (s : S) : b_S s = M_ℝ (f s) := by
    simp [b_S, b_κ, v, f]
  refine ⟨f, hf_inj, fun u v' huv ↦ ?_⟩
  let w : S → ℝ := u - v'
  have hw_mul : (M_ℝ.submatrix f id) *ᵥ w = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hw_dot : ∀ s : S, b_S s ⬝ᵥ w = 0 := fun s ↦ by
    rw [hb_S_apply s]
    simpa [Matrix.mulVec, dotProduct] using congrFun hw_mul s
  ext s
  have hrepr := b_S.sum_repr (Pi.single s (1 : ℝ))
  have hs_dot : (Pi.single s (1 : ℝ)) ⬝ᵥ w = w s := by
    rw [dotProduct, Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      simp [Pi.single_eq_of_ne hts]
    · intro hs
      exact False.elim (hs (Finset.mem_univ s))
  rw [← sub_eq_zero]
  change w s = 0
  rw [← hs_dot, ← hrepr, sum_dotProduct]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [smul_dotProduct, hw_dot t, smul_zero]

/-- If a standard-form linear program with bidirected integer constraint matrix `A`, integer
right-hand side `b`, and arbitrary real objective `c` admits an optimal solution, then it admits a
half-integral optimal solution. -/
theorem exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix_real
    {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} (hA : IsBidirectedMatrix A) (b : m → ℤ) (c : n → ℝ)
    (hopt : ∃ x : n → ℝ, LinearProgramming.IsPrimalOptimal
      (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) c x) :
    ∃ x : n → ℝ, IsHalfIntegralVec x ∧ LinearProgramming.IsPrimalOptimal
      (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) c x := by
  classical
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let b_ℝ : m → ℝ := fun i ↦ (b i : ℝ)
  have hK : (∃ k : ℕ, ∃ x : n → ℝ, LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c x ∧
      (Finset.univ.filter fun j ↦ x j ≠ 0).card = k) := by
    obtain ⟨x₀, hx₀⟩ := hopt
    exact ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨xStar, hxStar, hcard_eq⟩ := Nat.find_spec hK
  have hmin_card : ∀ x', LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c x' →
      (Finset.univ.filter fun j ↦ xStar j ≠ 0).card ≤
        (Finset.univ.filter fun j ↦ x' j ≠ 0).card := fun x' hx' ↦ by
    rw [hcard_eq]
    exact Nat.find_min' hK ⟨x', hx', rfl⟩
  have hmin : ∀ x', LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c x' →
      (∀ j, xStar j = 0 → x' j = 0) → ∀ j, xStar j ≠ 0 → x' j ≠ 0 := by
    intro x' hx' hsupp j₁ hj₁ hj₁'
    have hsub : (Finset.univ.filter fun j ↦ x' j ≠ 0) ⊆
        (Finset.univ.filter fun j ↦ xStar j ≠ 0) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj ⊢
      exact fun hj0 ↦ hj (hsupp j hj0)
    have hssub : (Finset.univ.filter fun j ↦ x' j ≠ 0) ⊂
        (Finset.univ.filter fun j ↦ xStar j ≠ 0) :=
      (Finset.ssubset_iff_of_subset hsub).mpr
        ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩, by simp [hj₁']⟩
    have hlt := Finset.card_lt_card hssub
    have hle := hmin_card x' hx'
    omega
  let S := {j : n // xStar j ≠ 0}
  let M : Matrix m S ℤ := A.submatrix id Subtype.val
  let M_ℝ : Matrix m S ℝ := M.map (Int.cast : ℤ → ℝ)
  have hM_ℝ_eq : M_ℝ = A_ℝ.submatrix id Subtype.val := by
    ext i s; rfl
  have hM_inj : Function.Injective M_ℝ.mulVec := by
    rw [hM_ℝ_eq]
    exact mulVec_injective_on_support_of_minimal A_ℝ b_ℝ c xStar hxStar hmin
  obtain ⟨f, hf_inj, hB_ℝ_inj⟩ := exists_injective_row_submatrix_injective hM_inj
  let B : Matrix S S ℤ := M.submatrix f id
  have hB_bidir : IsBidirectedMatrix B :=
    (hA.submatrix_of_injective Function.injective_id Subtype.val).submatrix_of_injective
      hf_inj id
  have hB_inj : Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := by
    have hBeq : B.map (Int.cast : ℤ → ℝ) = M_ℝ.submatrix f id := by
      ext s t; rfl
    rwa [hBeq]
  have hBx : (B.map (Int.cast : ℤ → ℝ)) *ᵥ (fun t : S ↦ xStar t.1) =
      fun s : S ↦ (b (f s) : ℝ) := by
    ext s
    have hrow : (∑ j : n, (A (f s) j : ℝ) * xStar j) = (b (f s) : ℝ) := by
      simpa [A_ℝ, b_ℝ, Matrix.mulVec, dotProduct] using
        congrFun hxStar.isPrimalFeasible.mulVec_eq (f s)
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun j : n ↦ xStar j ≠ 0)
      (fun j ↦ (A (f s) j : ℝ) * xStar j)
    have hzero : (∑ j : {j : n // ¬ xStar j ≠ 0}, (A (f s) j.1 : ℝ) * xStar j.1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [not_not.mp j.2]
    have hsum : (∑ t : S, (A (f s) t.1 : ℝ) * xStar t.1) = (b (f s) : ℝ) := by
      linarith [hsplit, hzero, hrow]
    simpa [B, M, Matrix.mulVec, dotProduct] using hsum
  have hxS_half := isHalfIntegralVec_of_bidirected_mulVec_injective hB_bidir hB_inj hBx
  refine ⟨xStar, fun j ↦ ?_, hxStar⟩
  by_cases hj : xStar j ≠ 0
  · exact hxS_half ⟨j, hj⟩
  · exact ⟨0, by simp [not_not.mp hj]⟩

/-- For an integer matrix `A : Matrix m n ℤ` satisfying `IsBidirectedMatrix A` and integral vectors
`b : m → ℤ` and `c : n → ℤ`, the standard-form linear program
`min { ⟨c, x⟩ | A x = b, x ≥ 0 }` admits a half-integral optimal solution whenever an optimal
solution exists. -/
theorem exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix
    {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℤ} (hA : IsBidirectedMatrix A) (b : m → ℤ) (c : n → ℤ)
    (hopt : ∃ x : n → ℝ, LinearProgramming.IsPrimalOptimal
      (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) (fun j ↦ (c j : ℝ)) x) :
    ∃ x : n → ℝ, IsHalfIntegralVec x ∧ LinearProgramming.IsPrimalOptimal
      (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) (fun j ↦ (c j : ℝ)) x :=
  exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix_real hA b (fun j ↦ (c j : ℝ)) hopt

end StandardFormLP

/-! ### Concrete sharpness and rectangular witnesses -/

section Witnesses

/-- Odd-cycle `3 × 3` incidence matrix `[[1, 0, 1], [1, 1, 0], [0, 1, 1]]`. -/
def oddCycleMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 2 | 1, 0 | 1, 1 | 2, 1 | 2, 2 => 1
    | _, _ => 0

/-- `oddCycleMatrix` satisfies the bidirected column bound `∑ i, (A i j).natAbs ≤ 2`. -/
theorem isBidirectedMatrix_oddCycleMatrix : IsBidirectedMatrix oddCycleMatrix := by
  intro j
  fin_cases j <;> decide

/-- The vector `(1/2, 1/2, 1/2)` in `Fin 3 → ℝ` is half-integral. -/
theorem half_isHalfIntegralVec_fin_three :
    IsHalfIntegralVec (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) :=
  fun _ ↦ ⟨1, by norm_num⟩

/-- The vector `(1/3, 1/3, 1/3)` in `Fin 3 → ℝ` is not half-integral. -/
theorem third_not_isHalfIntegralVec_fin_three :
    ¬ IsHalfIntegralVec (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
  intro h
  obtain ⟨z, hz⟩ := h 0
  have hz2 : (3 : ℝ) * (z : ℝ) = 2 := by linarith
  have hz_int : 3 * z = 2 := by exact_mod_cast hz2
  omega

/-- For `oddCycleMatrix` with `b = (1, 1, 1)` and `c = (1, 1, 1)`, the vector `(1/2, 1/2, 1/2)` is
the unique primal feasible and optimal solution, is half-integral, and does not lie in
`intPoints (Fin 3)` (demonstrating sharpness of half-integrality over integrality). -/
theorem oddCycle_unique_isPrimalOptimal :
    let A_ℝ : Matrix (Fin 3) (Fin 3) ℝ := oddCycleMatrix.map (Int.cast : ℤ → ℝ)
    let b_ℝ : Fin 3 → ℝ := fun _ ↦ 1
    let c_ℝ : Fin 3 → ℝ := fun _ ↦ 1
    let xHalf : Fin 3 → ℝ := fun _ ↦ 1 / 2
    IsHalfIntegralVec xHalf ∧
      xHalf ∉ intPoints (Fin 3) ∧
      LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c_ℝ xHalf ∧
      ∀ x : Fin 3 → ℝ, LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ x → x = xHalf := by
  intro A_ℝ b_ℝ c_ℝ xHalf
  have huniq : ∀ x : Fin 3 → ℝ, LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ x → x = xHalf := by
    intro x hx
    have h0 := congrFun hx.mulVec_eq 0
    have h1 := congrFun hx.mulVec_eq 1
    have h2 := congrFun hx.mulVec_eq 2
    simp only [A_ℝ, oddCycleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.map_apply, Matrix.of_apply, b_ℝ] at h0 h1 h2
    norm_num at h0 h1 h2
    have hx0 : x 0 = 1 / 2 := by linarith
    have hx1 : x 1 = 1 / 2 := by linarith
    have hx2 : x 2 = 1 / 2 := by linarith
    ext i
    fin_cases i <;> simp [xHalf, hx0, hx1, hx2]
  have hfeas : LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ xHalf := by
    refine ⟨?_, fun _ ↦ by norm_num⟩
    ext i
    fin_cases i <;>
      simp [A_ℝ, oddCycleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, b_ℝ, xHalf] <;>
      norm_num
  have hopt : LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c_ℝ xHalf :=
    ⟨hfeas, fun x hx ↦ by rw [huniq x hx]⟩
  have hnot_int : xHalf ∉ intPoints (Fin 3) := by
    intro hint
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint 0
    have hz2 : 2 * z = 1 := by
      have hr : (2 : ℝ) * (z : ℝ) = 1 := by simp only [xHalf] at hz; linarith
      exact_mod_cast hr
    omega
  exact ⟨half_isHalfIntegralVec_fin_three, hnot_int, hopt, huniq⟩

/-- Rectangular `2 × 3` bidirected integer matrix `[[1, 1, 1], [1, -1, 0]]`. -/
def rectBidirectedMatrix : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, _ => 1
    | 1, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

/-- `rectBidirectedMatrix` satisfies the row-summed bidirected column bound `IsBidirectedMatrix`
over `Fin 2 × Fin 3`. -/
theorem isBidirectedMatrix_rectBidirectedMatrix : IsBidirectedMatrix rectBidirectedMatrix := by
  intro j
  fin_cases j <;> decide

/-- Rectangular `Fin 2 × Fin 3` (`m = 2 ≠ 3 = n`) witness exercising
`exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix` and producing a fractional half-integral
optimal solution `(1/2, 1/2, 0)` outside `intPoints (Fin 3)`. -/
theorem rectBidirected_exists_halfIntegral_isPrimalOptimal :
    let b : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
    let c : Fin 3 → ℤ := fun j ↦ if j = 2 then 1 else 0
    ∃ x : Fin 3 → ℝ, IsHalfIntegralVec x ∧ x ∉ intPoints (Fin 3) ∧
      LinearProgramming.IsPrimalOptimal
        (rectBidirectedMatrix.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))
        (fun j ↦ (c j : ℝ)) x := by
  intro b c
  let A_ℝ : Matrix (Fin 2) (Fin 3) ℝ := rectBidirectedMatrix.map (Int.cast : ℤ → ℝ)
  let b_ℝ : Fin 2 → ℝ := fun i ↦ (b i : ℝ)
  let c_ℝ : Fin 3 → ℝ := fun j ↦ (c j : ℝ)
  let x₀ : Fin 3 → ℝ := fun j ↦ if j = 2 then 0 else 1 / 2
  have hx₀_feas : LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ x₀ := by
    refine ⟨?_, fun j ↦ by fin_cases j <;> simp [x₀]⟩
    ext i
    fin_cases i <;>
      simp [A_ℝ, rectBidirectedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        b_ℝ, b, x₀];
      norm_num
  have hc_obj : ∀ x, LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ x → c_ℝ ⬝ᵥ x = x 2 := by
    intro x _
    simp [c_ℝ, c, dotProduct]
  have hx₀_opt : LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c_ℝ x₀ := by
    refine ⟨hx₀_feas, fun x hx ↦ ?_⟩
    rw [hc_obj x₀ hx₀_feas, hc_obj x hx]
    simpa [x₀] using hx.nonneg 2
  obtain ⟨x, hx_half, hx_opt⟩ :=
    exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix
      isBidirectedMatrix_rectBidirectedMatrix b c ⟨x₀, hx₀_opt⟩
  have hx_eq : x = x₀ := by
    have hle := hx₀_opt.le_dotProduct hx_opt.isPrimalFeasible
    have hge := hx_opt.le_dotProduct hx₀_feas
    have hx2 : x 2 = 0 := by
      have h1 := hc_obj x hx_opt.isPrimalFeasible
      have h2 := hc_obj x₀ hx₀_feas
      simp [x₀] at h2
      linarith
    have h0 := congrFun hx_opt.isPrimalFeasible.mulVec_eq 0
    have h1 := congrFun hx_opt.isPrimalFeasible.mulVec_eq 1
    simp only [rectBidirectedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.map_apply, Matrix.of_apply, b] at h0 h1
    norm_num at h0 h1
    ext j
    fin_cases j <;> simp [x₀] <;> linarith
  have hx_not_int : x ∉ intPoints (Fin 3) := by
    rw [hx_eq]
    intro hint
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint 0
    have hz2 : 2 * z = 1 := by
      have hr : (2 : ℝ) * (z : ℝ) = 1 := by simp [x₀] at hz; linarith
      exact_mod_cast hr
    omega
  exact ⟨x, hx_half, hx_not_int, hx_opt⟩

/-- Negative `Fin 3 × Fin 2` witness whose first `n = 2` rows have column `natAbs` sum `1 ≤ 2`,
while the full `m = 3` row sum of column `0` is `3 > 2`. -/
def nonBidirectedFin3x2Matrix : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 0 => 2
    | _, _ => 0

/-- `nonBidirectedFin3x2Matrix` fails `IsBidirectedMatrix` because its column-`0` row `natAbs` sum
over all `m = 3` rows equals `3`. -/
theorem not_isBidirectedMatrix_nonBidirectedFin3x2Matrix :
    ¬ IsBidirectedMatrix nonBidirectedFin3x2Matrix := by
  intro h
  have h0 : ∑ i : Fin 3, (nonBidirectedFin3x2Matrix i 0).natAbs ≤ 2 := h 0
  have hval : ∑ i : Fin 3, (nonBidirectedFin3x2Matrix i 0).natAbs = 3 := by decide
  omega

end Witnesses

end Papers.arxiv_2303_06320
