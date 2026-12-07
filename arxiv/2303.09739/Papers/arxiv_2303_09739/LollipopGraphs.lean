/-
Copyright (c) 2026 Lean Formalization Authors. Released under CC0 1.0 Universal.
Source: arXiv:2303.09739v1 (CC0 1.0) — R. C. Díaz, A. I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph",
J. Algebra Appl. (2026), doi:10.1142/s0219498827502483.
-/
module

public import Papers.arxiv_2303_09739.JacobiPath
public import Papers.arxiv_2303_09739.SpectrumOrdering

/-!
# Spectral Realizations and Strong Spectral Property on Lollipop Graphs

This module formalizes the lollipop-graph spectral characterization of Section 2
(`main.tex:323-326`) together with reusable zero-forcing SSP and clique-gluing infrastructure:

1. **Zero-forcing Strong Spectral Property** (`hasStrongSpectralProperty_of_unique_next_neighbor`):
   every matrix in $\mathcal{S}(L_{k,p})$ ($k \ge 1$) automatically satisfies
   `HasStrongSpectralProperty`.
2. **Lollipop spectral characterization** (`exists_mem_symmPattern_lollipopGraph_ssp_iff`,
   Theorem 2.1, `main.tex:323`): for $k \ge 2$ and $|\Lambda| = k + p$, $\Lambda$ is realized by
   a matrix $A \in \mathcal{S}(L_{k,p})$ with SSP if and only if $\Lambda$ has at least $p + 2$
   distinct elements.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open scoped Matrix

/-! ### Zero-Forcing Strong Spectral Property along Clique-to-Path Orderings -/

/-- If a simple graph $G$ on `Fin N` begins with a clique $\{0, \dots, m_0\}$ whose internal
vertices $< m_0$ have no edges outside $\{0, \dots, m_0\}$, and every subsequent vertex
$m \in \{m_0, \dots, N - 2\}$ has $m + 1$ as its unique neighbor $> m$, then every matrix
$A \in \mathcal{S}(G)$ automatically satisfies the strong spectral property. -/
theorem hasStrongSpectralProperty_of_unique_next_neighbor {N m₀ : ℕ} (_hm₀ : m₀ < N)
    {G : SimpleGraph (Fin N)}
    (hcliq : ∀ i j : Fin N, i.1 ≤ m₀ → j.1 ≤ m₀ → i ≠ j → G.Adj i j)
    (hint : ∀ i z : Fin N, i.1 < m₀ → G.Adj i z → z.1 ≤ m₀)
    (hnext : ∀ (m : ℕ) (hm : m + 1 < N), m₀ ≤ m →
      G.Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ ∧
        ∀ z : Fin N, G.Adj ⟨m, by omega⟩ z → z.1 ≤ m + 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ G.symmPattern ℝ) :
    HasStrongSpectralProperty A := by
  rw [G.mem_symmPattern_iff] at hA
  rcases hA with ⟨hAsymm, hApat⟩
  refine ⟨hAsymm, fun X hXsymm hcomm hAX hIX ↦ ?_⟩
  have hXdiag : ∀ i : Fin N, X i i = 0 := by
    intro i
    have h := congr_fun (congr_fun hIX i) i
    simpa [Matrix.hadamard_apply] using h
  have hXadj : ∀ i j : Fin N, G.Adj i j → X i j = 0 := by
    intro i j hadj
    have hne : i ≠ j := G.ne_of_adj hadj
    have hAij : A i j ≠ 0 := (hApat i j hne).mpr hadj
    have h := congr_fun (congr_fun hAX i) j
    simp only [Matrix.hadamard_apply, Matrix.zero_apply, mul_eq_zero] at h
    exact h.resolve_left hAij
  have hkill : ∀ t : ℕ, t < N → ∀ i j : Fin N, i.1 ≤ t → j.1 ≤ t → X i j = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ i j hi hj
      have hij : i = j := Fin.ext (by omega)
      subst hij
      exact hXdiag i
    | succ m ih =>
      intro hm1
      by_cases hle_m₀ : m + 1 ≤ m₀
      · intro i j hi hj
        by_cases hij : i = j
        · subst hij
          exact hXdiag i
        · exact hXadj i j (hcliq i j (by omega) (by omega) hij)
      · have hm₀_le : m₀ ≤ m := by omega
        have ih_m := ih (by omega)
        have hcol : ∀ x : Fin N, x.1 ≤ m → X x ⟨m + 1, hm1⟩ = 0 := by
          intro x hx
          by_cases hxm : x.1 = m
          · have hx_eq : x = ⟨m, by omega⟩ := Fin.ext hxm
            rw [hx_eq]
            exact hXadj _ _ (hnext m hm1 hm₀_le).1
          · have hx_lt : x.1 < m := by omega
            let vm : Fin N := ⟨m, by omega⟩
            let vm1 : Fin N := ⟨m + 1, hm1⟩
            have hAX_xm : (A * X) x vm = 0 := by
              rw [Matrix.mul_apply]
              refine Finset.sum_eq_zero fun z _ ↦ ?_
              by_cases hxz : x = z
              · subst hxz
                rw [ih_m x vm (by omega) (by dsimp [vm]; exact le_rfl), mul_zero]
              · by_cases hAxz : A x z = 0
                · rw [hAxz, zero_mul]
                · have hadj_xz : G.Adj x z := (hApat x z hxz).mp hAxz
                  have hz_le : z.1 ≤ m := by
                    by_cases hxm₀ : x.1 < m₀
                    · exact (hint x z hxm₀ hadj_xz).trans hm₀_le
                    · have h1 := (hnext x.1 (by omega) (by omega)).2 z hadj_xz
                      omega
                  rw [ih_m z vm hz_le (by dsimp [vm]; exact le_rfl), mul_zero]
            have hXA_xm : (X * A) x vm = X x vm1 * A vm1 vm := by
              rw [Matrix.mul_apply, Finset.sum_eq_single vm1]
              · intro z _ hzne
                by_cases hzm : z = vm
                · subst hzm
                  rw [ih_m x vm hx (by dsimp [vm]; exact le_rfl), zero_mul]
                · by_cases hAzm : A z vm = 0
                  · rw [hAzm, mul_zero]
                  · have hadj_mz : G.Adj vm z := G.adj_symm ((hApat z vm hzm).mp hAzm)
                    have hz_le1 : z.1 ≤ m + 1 := (hnext m hm1 hm₀_le).2 z hadj_mz
                    have hz_ne1 : z.1 ≠ m + 1 := fun h ↦ hzne (Fin.ext h)
                    rw [ih_m x z hx (by omega), zero_mul]
              · intro hmem
                exact (hmem (Finset.mem_univ _)).elim
            have hcomm_xm := congr_fun (congr_fun hcomm x) vm
            simp only [Matrix.sub_apply, Matrix.zero_apply, hAX_xm, hXA_xm, zero_sub,
              neg_eq_zero, mul_eq_zero] at hcomm_xm
            have hA_ne : A vm1 vm ≠ 0 :=
              (hApat vm1 vm (fun h ↦ by
                have hv := congr_arg Fin.val h
                dsimp [vm, vm1] at hv
                omega)).mpr (G.adj_symm (hnext m hm1 hm₀_le).1)
            exact hcomm_xm.resolve_right hA_ne
        intro i j hi hj
        by_cases hi1 : i.1 = m + 1
        · have hi_eq : i = ⟨m + 1, hm1⟩ := Fin.ext hi1
          by_cases hj1 : j.1 = m + 1
          · have hj_eq : j = ⟨m + 1, hm1⟩ := Fin.ext hj1
            rw [hi_eq, hj_eq]
            exact hXdiag _
          · rw [hXsymm.apply j i, hi_eq]
            exact hcol j (by omega)
        · by_cases hj1 : j.1 = m + 1
          · have hj_eq : j = ⟨m + 1, hm1⟩ := Fin.ext hj1
            rw [hj_eq]
            exact hcol i (by omega)
          · exact ih_m i j (by omega) (by omega)
  ext i j
  exact hkill (N - 1) (by have := i.2; omega) i j (by have := i.2; omega)
    (by have := j.2; omega)

/-- Every matrix in $\mathcal{S}(L_{k,p})$ ($k \ge 1$) automatically satisfies the strong spectral
property. -/
theorem hasStrongSpectralProperty_of_mem_symmPattern_lollipopGraph {k p : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k ⊕ Fin p) (Fin k ⊕ Fin p) ℝ}
    (hA : A ∈ (lollipopGraph k p).symmPattern ℝ) :
    HasStrongSpectralProperty A := by
  let e : Fin (k + p) ≃ Fin k ⊕ Fin p := finSumFinEquiv.symm
  let G' : SimpleGraph (Fin (k + p)) := (lollipopGraph k p).comap e
  let A' : Matrix (Fin (k + p)) (Fin (k + p)) ℝ := A.reindex e.symm e.symm
  have hA' : A' ∈ G'.symmPattern ℝ := by
    rw [G'.mem_symmPattern_iff]
    rw [(lollipopGraph k p).mem_symmPattern_iff] at hA
    refine ⟨hA.1.submatrix e, fun i j hij ↦ ?_⟩
    simp only [A', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, G',
      SimpleGraph.comap_adj]
    exact hA.2 (e i) (e j) (e.injective.ne hij)
  have he_inl : ∀ (x : Fin (k + p)) (hx : x.1 < k), e x = .inl ⟨x.1, hx⟩ := by
    intro x hx
    change finSumFinEquiv.symm x = .inl ⟨x.1, hx⟩
    apply finSumFinEquiv.injective
    simp
  have he_inr : ∀ (x : Fin (k + p)) (hx : k ≤ x.1),
      e x = .inr ⟨x.1 - k, by omega⟩ := by
    intro x hx
    change finSumFinEquiv.symm x = .inr ⟨x.1 - k, by omega⟩
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    exact Fin.ext (by dsimp; omega)
  have hSSP' : HasStrongSpectralProperty A' := by
    refine hasStrongSpectralProperty_of_unique_next_neighbor (m₀ := k - 1) (by omega)
      ?_ ?_ ?_ hA'
    · intro i j hi hj hij
      change (lollipopGraph k p).Adj (e i) (e j)
      rw [he_inl i (by omega), he_inl j (by omega), lollipopGraph_adj_inl_inl]
      intro h
      exact hij (Fin.ext (Fin.mk.inj h))
    · intro i z hi hadj
      change (lollipopGraph k p).Adj (e i) (e z) at hadj
      rw [he_inl i (by omega)] at hadj
      by_cases hzk : z.1 < k
      · omega
      · rw [he_inr z (by omega), lollipopGraph_adj_inl_inr] at hadj
        dsimp at hadj
        omega
    · intro m hm hm_ge
      constructor
      · change (lollipopGraph k p).Adj (e ⟨m, by omega⟩) (e ⟨m + 1, hm⟩)
        by_cases hmk : m = k - 1
        · rw [he_inl ⟨m, by omega⟩ (by dsimp; omega), he_inr ⟨m + 1, hm⟩ (by dsimp; omega),
            lollipopGraph_adj_inl_inr]
          dsimp
          omega
        · rw [he_inr ⟨m, by omega⟩ (by dsimp; omega), he_inr ⟨m + 1, hm⟩ (by dsimp; omega),
            lollipopGraph_adj_inr_inr, SimpleGraph.pathGraph_adj]
          left
          dsimp
          omega
      · intro z hadj
        change (lollipopGraph k p).Adj (e ⟨m, by omega⟩) (e z) at hadj
        by_cases hmk : m = k - 1
        · rw [he_inl ⟨m, by omega⟩ (by dsimp; omega)] at hadj
          by_cases hzk : z.1 < k
          · omega
          · rw [he_inr z (by omega), lollipopGraph_adj_inl_inr] at hadj
            dsimp at hadj
            omega
        · rw [he_inr ⟨m, by omega⟩ (by dsimp; omega)] at hadj
          by_cases hzk : z.1 < k
          · rw [he_inl z hzk, lollipopGraph_adj_inr_inl] at hadj
            omega
          · rw [he_inr z (by omega), lollipopGraph_adj_inr_inr,
              SimpleGraph.pathGraph_adj] at hadj
            dsimp at hadj
            omega
  have hA_back : A = A'.reindex e e := by
    ext x y
    simp [A']
  rw [hA_back]
  exact hSSP'.reindex e

/-! ### Distinct Eigenvalue Lower Bounds via Distance-Level Walks -/

/-- Every matrix $A \in \mathcal{S}(L_{k,p})$ ($k \ge 2$) has at least $p + 2$ distinct
eigenvalues. -/
theorem lollipopGraph_distinctEigenvalueCount_ge {k p : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin k ⊕ Fin p) (Fin k ⊕ Fin p) ℝ}
    (hA : A ∈ (lollipopGraph k p).symmPattern ℝ) :
    p + 2 ≤ distinctEigenvalueCount A := by
  let ℓ : Fin k ⊕ Fin p → ℕ
    | .inl i => if i.1 = 0 then 0 else 1
    | .inr j => j.1 + 2
  let w : Fin (p + 2) → Fin k ⊕ Fin p := fun r ↦
    if hr0 : r.1 = 0 then .inl ⟨0, by omega⟩
    else if hr1 : r.1 = 1 then .inl ⟨k - 1, by omega⟩
    else .inr ⟨r.1 - 2, by omega⟩
  refine distinctEigenvalueCount_ge_of_levelWalk hA (p + 1) ℓ ?_ w ?_ ?_ ?_
  · rintro (i | i) (j | j) hadj
    · simp only [ℓ]
      split_ifs <;> omega
    · rw [lollipopGraph_adj_inl_inr] at hadj
      have hi0 : i.1 ≠ 0 := by omega
      simp [ℓ, hi0, hadj.2]
    · rw [lollipopGraph_adj_inr_inl] at hadj
      simp only [ℓ]
      split_ifs <;> omega
    · rw [lollipopGraph_adj_inr_inr, SimpleGraph.pathGraph_adj] at hadj
      simp only [ℓ]
      omega
  · intro r
    dsimp [w]
    by_cases hr0 : r.1 = 0
    · simp [hr0, ℓ]
    · by_cases hr1 : r.1 = 1
      · have hk0 : ¬(k - 1 = 0) := by omega
        simp [hr1, ℓ, hk0]
      · simp only [hr0, hr1, ↓reduceDIte, ℓ]
        omega
  · intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [w, ↓reduceDIte, Nat.reduceAdd, Nat.one_ne_zero, lollipopGraph_adj_inl_inl,
        ne_eq, Fin.ext_iff]
      omega
    · by_cases hr1 : r = 1
      · subst hr1
        change (lollipopGraph k p).Adj (.inl ⟨k - 1, by omega⟩) (.inr ⟨0, by omega⟩)
        rw [lollipopGraph_adj_inl_inr]
        dsimp
        omega
      · have h10 : ¬(r + 1 = 0) := by omega
        have h11 : ¬(r + 1 = 1) := by omega
        simp only [w, hr0, hr1, h10, h11, ↓reduceDIte, lollipopGraph_adj_inr_inr,
          SimpleGraph.pathGraph_adj]
        left
        omega
  · intro r hr z hadj hℓz
    by_cases hr0 : r = 0
    · subst hr0
      simp only [w, Nat.zero_add, Nat.one_ne_zero, ↓reduceDIte] at hadj ⊢
      rcases z with i | j
      · by_cases hi0 : i.1 = 0
        · exact congr_arg Sum.inl (Fin.ext hi0)
        · simp only [ℓ, hi0, ↓reduceIte] at hℓz
          omega
      · simp only [ℓ] at hℓz
        omega
    · by_cases hr1 : r = 1
      · subst hr1
        dsimp only [w] at hadj ⊢
        simp only [Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceDIte] at hadj ⊢
        rcases z with i | j
        · rw [lollipopGraph_adj_inl_inr] at hadj
          exact congr_arg Sum.inl (Fin.ext (by dsimp; omega))
        · rw [lollipopGraph_adj_inr_inr, SimpleGraph.pathGraph_adj] at hadj
          simp only [ℓ] at hℓz
          dsimp at hadj
          omega
      · have h10 : ¬(r + 1 = 0) := by omega
        have h11 : ¬(r + 1 = 1) := by omega
        simp only [w, hr0, hr1, h10, h11, ↓reduceDIte] at hadj ⊢
        rcases z with i | j
        · rw [lollipopGraph_adj_inl_inr] at hadj
          dsimp at hadj
          omega
        · rw [lollipopGraph_adj_inr_inr, SimpleGraph.pathGraph_adj] at hadj
          simp only [ℓ] at hℓz
          dsimp at hadj
          exact congr_arg Sum.inr (Fin.ext (by dsimp; omega))

/-! ### Reusable Clique-Block Gluing Helper -/

/-- Extracts $m$ distinct elements from $\Lambda$ in strictly decreasing order together with
the complementary multiset of remaining eigenvalues. -/
theorem extract_strictAnti_subset {m : ℕ} (Λ : Multiset ℝ) (hm : m ≤ Λ.toFinset.card) :
    ∃ (α : Fin m → ℝ) (U : Multiset ℝ),
      StrictAnti α ∧
      (List.ofFn α : Multiset ℝ) + U = Λ ∧
      U.card = Λ.card - m := by
  rcases Finset.exists_subset_card_eq hm with ⟨S₀, hS₀_sub, hS₀_card⟩
  let emb := S₀.orderEmbOfFin hS₀_card
  let α : Fin m → ℝ := fun i ↦ emb (Fin.rev i)
  have hα : StrictAnti α := fun i j hij ↦ emb.strictMono (Fin.rev_lt_rev.mpr hij)
  have hnodup : (List.ofFn α).Nodup := List.nodup_ofFn.mpr hα.injective
  have hle : (List.ofFn α : Multiset ℝ) ≤ Λ := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ (List.ofFn α : Multiset ℝ)
    · have hc1 : Multiset.count x (List.ofFn α : Multiset ℝ) = 1 := by
        rw [Multiset.coe_count]
        exact List.count_eq_one_of_mem hnodup (Multiset.mem_coe.mp hx)
      rw [hc1]
      rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨i, rfl⟩
      have hmem_S₀ : α i ∈ S₀ := Finset.orderEmbOfFin_mem S₀ hS₀_card (Fin.rev i)
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hS₀_sub hmem_S₀))
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le _
  let U : Multiset ℝ := Λ - (List.ofFn α : Multiset ℝ)
  have hadd : (List.ofFn α : Multiset ℝ) + U = Λ := add_tsub_cancel_of_le hle
  have hcard : U.card = Λ.card - m := by
    have hc := congr_arg Multiset.card hadd
    rw [Multiset.card_add, Multiset.coe_card, List.length_ofFn] at hc
    omega
  exact ⟨α, U, hα, hadd, hcard⟩

/-- Constructs a complete-graph block $B \in \mathcal{S}(K_m)$ with unit all-ones
eigenvector $u$ for $\mu$ and remaining eigenvalue multiset $U$. -/
theorem exists_clique_gluing_block {m : ℕ} (hm : 1 ≤ m) (μ : ℝ) (U : Multiset ℝ)
    (hU_card : U.card = m - 1) (hcond : 2 ≤ m → ∃ u ∈ U, u ≠ μ) :
    ∃ (B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ),
      B ∈ (⊤ : SimpleGraph (Fin m)).symmPattern ℝ ∧
      u ⬝ᵥ u = 1 ∧
      B *ᵥ u = μ • u ∧
      (∀ w : Fin m, u w ≠ 0) ∧
      (symmSpectrum B).erase μ = U := by
  by_cases hm1 : m = 1
  · subst hm1
    have hU0 : U = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hU0
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ μ
    let u : Fin 1 → ℝ := fun _ ↦ 1
    refine ⟨B, u, ?_, ?_, ?_, fun _ ↦ one_ne_zero, ?_⟩
    · rw [SimpleGraph.mem_symmPattern_top_iff]
      exact ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    · simp [dotProduct, u]
    · ext i
      simp [Matrix.mulVec, dotProduct, B, u]
    · have hchar : B.charpoly = Polynomial.X - Polynomial.C μ := by
        rw [Matrix.charpoly, Matrix.det_unique]
        simp [Matrix.charmatrix, B]
      change B.charpoly.roots.erase μ = 0
      rw [hchar, Polynomial.roots_X_sub_C]
      simp
  · have hm2 : 2 ≤ m := by omega
    rcases exists_completeGraph_matrix_first_eq hm2 μ U hU_card (hcond hm2) with
      ⟨d, hd0, hmult, hmem⟩
    let B : Matrix (Fin m) (Fin m) ℝ := diazJulioMatrix d
    let s : ℝ := (Real.sqrt (m : ℝ))⁻¹
    let u : Fin m → ℝ := fun _ ↦ s
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hs_ne : s ≠ 0 := inv_ne_zero hsqrt_pos.ne'
    have hrow : HasConstRowSum B μ := hd0 ▸ hasConstRowSum_diazJulioMatrix (by omega) d
    refine ⟨B, u, hmem, ?_, ?_, fun _ ↦ hs_ne, ?_⟩
    · simp only [dotProduct, u, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hsq : s * s = (m : ℝ)⁻¹ := by
        dsimp [s]
        field_simp [hsqrt_pos.ne', hm_pos.ne']
        exact (Real.sq_sqrt hm_pos.le).symm
      rw [hsq, mul_inv_cancel₀ hm_pos.ne']
    · have hu_smul : u = s • (fun _ : Fin m ↦ (1 : ℝ)) := by
        ext i
        simp [u]
      rw [hu_smul, Matrix.mulVec_smul, hrow]
      ext i
      simp [mul_comm]
    · rw [symmSpectrum_diazJulioMatrix, hmult, Multiset.erase_cons_head]

/-! ### Main Lollipop and Barbell Characterization Theorems -/

/-- **Lollipop Graph Spectral Characterization**: for $k \ge 2$, $p \ge 0$, and any multiset
$\Lambda$ of $k + p$ real numbers, $\Lambda$ is the spectrum of a matrix
$A \in \mathcal{S}(L_{k,p})$ satisfying the strong spectral property if and only if $\Lambda$
contains at least $p + 2$ distinct elements. -/
theorem exists_mem_symmPattern_lollipopGraph_ssp_iff {k p : ℕ} (hk : 2 ≤ k) (Λ : Multiset ℝ)
    (hcard : Λ.card = k + p) :
    (∃ A ∈ (lollipopGraph k p).symmPattern ℝ,
      HasStrongSpectralProperty A ∧ symmSpectrum A = Λ) ↔
      p + 2 ≤ Λ.toFinset.card := by
  constructor
  · rintro ⟨A, hA, _, rfl⟩
    exact lollipopGraph_distinctEigenvalueCount_ge hk hA
  · intro hdist
    rcases extract_strictAnti_subset Λ hdist with ⟨α, U, hα, hαU, hU_card⟩
    let c₁ : ℝ := if h : U = 0 then 0 else (Multiset.exists_mem_of_ne_zero h).choose
    have hc₁_mem : 2 ≤ k - 1 → c₁ ∈ U ∧ True := by
      intro hk3
      have hU_ne : U ≠ 0 := by
        intro h0
        rw [h0, Multiset.card_zero] at hU_card
        omega
      simp only [c₁, hU_ne, ↓reduceDIte]
      exact ⟨(Multiset.exists_mem_of_ne_zero hU_ne).choose_spec, trivial⟩
    have hJ_exists : ∃ J : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ,
        IsJacobiMatrix J ∧
        symmSpectrum J = (List.ofFn α : Multiset ℝ) ∧
        J 0 0 ≠ c₁ := by
      let idx1 : Fin (p + 2) := ⟨1, by omega⟩
      have hα01 : α idx1 < α 0 := hα (by rw [Fin.lt_def]; simp [idx1])
      let mu₁ : Fin (p + 1) → ℝ := fun i ↦ (α i.castSucc + α i.succ) / 2
      let mu₂ : Fin (p + 1) → ℝ := fun i ↦
        if i.1 = 0 then (2 * α 0 + α idx1) / 3
        else (α i.castSucc + α i.succ) / 2
      have hint₁ : StrictInterlaces α mu₁ := by
        intro i
        have hlt : α i.succ < α i.castSucc := hα (by rw [Fin.lt_def]; dsimp; omega)
        dsimp [mu₁]
        constructor <;> linarith
      have hint₂ : StrictInterlaces α mu₂ := by
        intro i
        dsimp [mu₂]
        by_cases hi0 : i.1 = 0
        · have hc : i.castSucc = 0 := Fin.ext (by simp [hi0])
          have hs : i.succ = idx1 := Fin.ext (by simp [hi0, idx1])
          simp only [hi0, ↓reduceIte]
          rw [hc, hs]
          constructor <;> linarith
        · simp only [hi0, ↓reduceIte]
          have hlt : α i.succ < α i.castSucc := hα (by rw [Fin.lt_def]; dsimp; omega)
          constructor <;> linarith
      rcases exists_isJacobiMatrix_of_strictInterlaces (k := p + 1) (by omega) α mu₁ hint₁ with
        ⟨J₁, hJ₁, _, hsp₁, hJ₁_0, _, _, _⟩
      rcases exists_isJacobiMatrix_of_strictInterlaces (k := p + 1) (by omega) α mu₂ hint₂ with
        ⟨J₂, hJ₂, _, hsp₂, hJ₂_0, _, _, _⟩
      by_cases h1 : J₁ 0 0 ≠ c₁
      · exact ⟨J₁, hJ₁, hsp₁, h1⟩
      · push Not at h1
        refine ⟨J₂, hJ₂, hsp₂, fun h2 ↦ ?_⟩
        have hsum_eq : (∑ i : Fin (p + 1), mu₁ i) = ∑ i : Fin (p + 1), mu₂ i := by
          linarith [hJ₁_0, hJ₂_0, h1, h2]
        have hsplit : ∀ f : Fin (p + 1) → ℝ,
            (∑ i : Fin (p + 1), f i) =
              f 0 + ∑ i ∈ Finset.univ.erase 0, f i := fun f ↦
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
        have herase : (∑ i ∈ Finset.univ.erase (0 : Fin (p + 1)), mu₁ i) =
            ∑ i ∈ Finset.univ.erase (0 : Fin (p + 1)), mu₂ i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp only [mu₁, mu₂, hi0, ↓reduceIte]
        rw [hsplit mu₁, hsplit mu₂, herase] at hsum_eq
        have h0_eq : mu₁ 0 = mu₂ 0 := by linarith
        have hc : (0 : Fin (p + 1)).castSucc = 0 := rfl
        have hs : (0 : Fin (p + 1)).succ = idx1 := rfl
        dsimp only [mu₁, mu₂] at h0_eq
        simp only [Fin.val_zero, ↓reduceIte] at h0_eq
        rw [hc, hs] at h0_eq
        linarith
    rcases hJ_exists with ⟨J, hJ, hJ_spec, hJ0_ne⟩
    rcases exists_clique_gluing_block (m := k - 1) (by omega) (J 0 0) U
      (by rw [hU_card, hcard]; omega)
      (fun hk3 ↦ ⟨c₁, (hc₁_mem hk3).1, hJ0_ne.symm⟩) with
      ⟨B, u, hB_pat, hu_norm, hu_eig, hu_nz, hB_erase⟩
    let A₁ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      Matrix.of fun i j ↦ J i.succ j.succ
    let b : Fin (p + 1) → ℝ := fun i ↦ J i.succ 0
    let C₀ : Matrix (Fin (p + 1) ⊕ Fin (k - 1)) (Fin (p + 1) ⊕ Fin (k - 1)) ℝ :=
      smigocBlockMatrix A₁ b u B
    let eJ : (Fin (p + 1) ⊕ Unit) ≃ Fin (p + 2) :=
      { toFun := fun x ↦ match x with
          | .inl i => i.succ
          | .inr () => 0
        invFun := fun y ↦
          if hy : y.1 = 0 then .inr () else .inl ⟨y.1 - 1, by omega⟩
        left_inv := by
          rintro (i | ⟨⟩)
          · have hne : ¬(i.succ.1 = 0) := by dsimp; omega
            simp only [hne, ↓reduceDIte]
            congr 1
          · simp
        right_inv := by
          intro y
          by_cases hy : y.1 = 0
          · simp only [hy, ↓reduceDIte]
            exact Fin.ext hy.symm
          · simp only [hy, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega) }
    have hfrom_eq : Matrix.fromBlocks A₁ (Matrix.of fun i (_ : Unit) ↦ b i)
        (Matrix.of fun (_ : Unit) j ↦ b j) (Matrix.of fun _ _ ↦ J 0 0) =
        J.reindex eJ.symm eJ.symm := by
      ext x y
      rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
      · rfl
      · rfl
      · simp [b, eJ, hJ.1.apply j.succ 0]
      · rfl
    have hC₀_spec : symmSpectrum C₀ = Λ := by
      rw [symmSpectrum_smigocBlockMatrix A₁ b (J 0 0) B u hu_norm hu_eig, hfrom_eq]
      change (J.reindex eJ.symm eJ.symm).charpoly.roots + (symmSpectrum B).erase (J 0 0) = Λ
      rw [Matrix.charpoly_reindex]
      change symmSpectrum J + (symmSpectrum B).erase (J 0 0) = Λ
      rw [hJ_spec, hB_erase, hαU]
    let eV : (Fin k ⊕ Fin p) ≃ (Fin (p + 1) ⊕ Fin (k - 1)) :=
      { toFun := fun x ↦ match x with
          | .inl i =>
            if hi : i.1 < k - 1 then .inr ⟨i.1, hi⟩
            else .inl ⟨0, by omega⟩
          | .inr j => .inl ⟨j.1 + 1, by omega⟩
        invFun := fun y ↦ match y with
          | .inl r =>
            if hr : r.1 = 0 then .inl ⟨k - 1, by omega⟩
            else .inr ⟨r.1 - 1, by omega⟩
          | .inr w => .inl ⟨w.1, by omega⟩
        left_inv := by
          rintro (i | j)
          · by_cases hi : i.1 < k - 1
            · simp only [hi, ↓reduceDIte]
            · simp only [hi, ↓reduceDIte]
              exact congr_arg Sum.inl (Fin.ext (by dsimp; omega))
          · have hne : ¬(j.1 + 1 = 0) := by omega
            simp only [hne, ↓reduceDIte]
            exact congr_arg Sum.inr (Fin.ext (by dsimp))
        right_inv := by
          rintro (r | w)
          · by_cases hr : r.1 = 0
            · have hnlt : ¬((⟨k - 1, by omega⟩ : Fin k).1 < k - 1) := by dsimp; omega
              simp only [hr, hnlt, ↓reduceDIte]
              exact congr_arg Sum.inl (Fin.ext hr.symm)
            · simp only [hr, ↓reduceDIte]
              exact congr_arg Sum.inl (Fin.ext (by dsimp; omega))
          · have hlt : (⟨w.1, by omega⟩ : Fin k).1 < k - 1 := w.2
            simp only [hlt, ↓reduceDIte] }
    let A : Matrix (Fin k ⊕ Fin p) (Fin k ⊕ Fin p) ℝ := C₀.reindex eV.symm eV.symm
    have hC₀_symm : C₀.IsSymm := by
      rw [SimpleGraph.mem_symmPattern_top_iff] at hB_pat
      refine Matrix.IsSymm.fromBlocks ?_ ?_ hB_pat.1
      · ext i j
        simp only [A₁, Matrix.transpose_apply, Matrix.of_apply]
        exact hJ.1.apply i.succ j.succ
      · ext i w
        simp [mul_comm]
    have hA_pat : A ∈ (lollipopGraph k p).symmPattern ℝ := by
      rw [(lollipopGraph k p).mem_symmPattern_iff]
      rw [SimpleGraph.mem_symmPattern_top_iff] at hB_pat
      have hJ_pat := hJ.mem_symmPattern_pathGraph
      rw [(SimpleGraph.pathGraph (p + 2)).mem_symmPattern_iff] at hJ_pat
      refine ⟨hC₀_symm.submatrix eV, fun x y hxy ↦ ?_⟩
      simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rcases x with i | i <;> rcases y with j | j
      · rw [lollipopGraph_adj_inl_inl]
        have hij : i ≠ j := fun h ↦ hxy (congr_arg Sum.inl h)
        simp only [iff_true_right hij, eV, Equiv.coe_fn_mk]
        by_cases hi : i.1 < k - 1
        · by_cases hj : j.1 < k - 1
          · simp only [hi, hj, ↓reduceDIte, C₀, smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂]
            exact hB_pat.2 _ _ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
          · simp only [hi, hj, ↓reduceDIte, C₀, smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁,
              Matrix.of_apply, b]
            refine mul_ne_zero (hu_nz _) ?_
            have hsym : J (⟨0, by omega⟩ : Fin (p + 1)).succ 0 =
                J 0 ⟨(0 : Fin (p + 2)).1 + 1, by simp⟩ := by
              have h1 := hJ.1.apply 0 (⟨0, by omega⟩ : Fin (p + 1)).succ
              have h2 : (⟨0, by omega⟩ : Fin (p + 1)).succ =
                  ⟨(0 : Fin (p + 2)).1 + 1, by simp⟩ := Fin.ext (by simp)
              exact h1.trans (by rw [h2])
            rw [hsym]
            exact (hJ.2.2 0 (by simp)).ne'
        · have hj : j.1 < k - 1 := by
            have : i.1 = k - 1 := by omega
            have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
            omega
          simp only [hi, hj, ↓reduceDIte, C₀, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂,
            Matrix.of_apply, b]
          refine mul_ne_zero ?_ (hu_nz _)
          have hsym : J (⟨0, by omega⟩ : Fin (p + 1)).succ 0 =
              J 0 ⟨(0 : Fin (p + 2)).1 + 1, by simp⟩ := by
            have h1 := hJ.1.apply 0 (⟨0, by omega⟩ : Fin (p + 1)).succ
            have h2 : (⟨0, by omega⟩ : Fin (p + 1)).succ =
                ⟨(0 : Fin (p + 2)).1 + 1, by simp⟩ := Fin.ext (by simp)
            exact h1.trans (by rw [h2])
          rw [hsym]
          exact (hJ.2.2 0 (by simp)).ne'
      · rw [lollipopGraph_adj_inl_inr]
        simp only [eV, Equiv.coe_fn_mk]
        by_cases hi : i.1 < k - 1
        · have hfalse : ¬(i.1 + 1 = k ∧ j.1 = 0) := by omega
          simp only [hi, ↓reduceDIte, C₀, smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁,
            Matrix.of_apply, b, hfalse, iff_false, not_not]
          have h0 : J (⟨j.1 + 1, by omega⟩ : Fin (p + 1)).succ 0 = 0 := by
            refine hJ.2.1 _ 0 ?_
            simp only [Fin.val_succ, Fin.val_zero]
            change 1 < Int.natAbs ((j.1 + 1 + 1 : ℤ) - 0)
            omega
          rw [h0, mul_zero]
        · have hik : i.1 + 1 = k := by omega
          simp only [hi, ↓reduceDIte, C₀, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
            A₁, Matrix.of_apply, hik, true_and]
          have hne_succ : (⟨0, by omega⟩ : Fin (p + 1)).succ ≠
              (⟨j.1 + 1, by omega⟩ : Fin (p + 1)).succ := by
            simp [Fin.ext_iff]
          rw [hJ_pat.2 _ _ hne_succ, SimpleGraph.pathGraph_adj]
          simp only [Fin.val_succ]
          dsimp
          omega
      · rw [lollipopGraph_adj_inr_inl]
        simp only [eV, Equiv.coe_fn_mk]
        by_cases hj : j.1 < k - 1
        · have hfalse : ¬(j.1 + 1 = k ∧ i.1 = 0) := by omega
          simp only [hj, ↓reduceDIte, C₀, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂,
            Matrix.of_apply, b, hfalse, iff_false, not_not]
          have h0 : J (⟨i.1 + 1, by omega⟩ : Fin (p + 1)).succ 0 = 0 := by
            refine hJ.2.1 _ 0 ?_
            simp only [Fin.val_succ, Fin.val_zero]
            change 1 < Int.natAbs ((i.1 + 1 + 1 : ℤ) - 0)
            omega
          rw [h0, zero_mul]
        · have hjk : j.1 + 1 = k := by omega
          simp only [hj, ↓reduceDIte, C₀, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁,
            A₁, Matrix.of_apply, hjk, true_and]
          have hne_succ : (⟨i.1 + 1, by omega⟩ : Fin (p + 1)).succ ≠
              (⟨0, by omega⟩ : Fin (p + 1)).succ := by
            simp [Fin.ext_iff]
          rw [hJ_pat.2 _ _ hne_succ, SimpleGraph.pathGraph_adj]
          simp only [Fin.val_succ]
          omega
      · rw [lollipopGraph_adj_inr_inr]
        have hij : i ≠ j := fun h ↦ hxy (congr_arg Sum.inr h)
        have hne_succ : (⟨i.1 + 1, by omega⟩ : Fin (p + 1)).succ ≠
            (⟨j.1 + 1, by omega⟩ : Fin (p + 1)).succ := by
          intro h
          have hv := congr_arg Fin.val h
          simp only [Fin.val_succ] at hv
          exact hij (Fin.ext (by omega))
        simp only [eV, Equiv.coe_fn_mk, C₀, smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁, A₁,
          Matrix.of_apply]
        rw [hJ_pat.2 _ _ hne_succ, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
        simp only [Fin.val_succ]
        omega
    refine ⟨A, hA_pat, hasStrongSpectralProperty_of_mem_symmPattern_lollipopGraph (by omega) hA_pat,
      ?_⟩
    change (C₀.reindex eV.symm eV.symm).charpoly.roots = Λ
    rw [Matrix.charpoly_reindex]
    exact hC₀_spec

end Papers.arxiv_2303_09739

end
