module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Kim, SungSoon Kim, "Modified
   Ariki-Koike algebra and Yokounuma-Hecke like relations", arXiv:2308.10387,
   https://arxiv.org/abs/2308.10387, DOI: https://doi.org/10.1007/s10468-024-10286-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Coxeter.Matsumoto
public import Papers.arxiv_2308_10387.SymmetricActions

/-!
# Yokonuma-Hecke Like Generators and Relations

This module formalizes the first part of Section 3 (`main.tex:989-1258`) of Kim-Kim
(`arXiv:2308.10387`):

- The elements $B'_{i,j}$, $e_i$, and $g_i = T_i + B'_{i,i+1}$ (`B'`, `e`, `g`, `B'Sub`, `eSub`),
  along with the identity $-(t_i - t_{i+1}) B'_{i,i+1} = B_i$ and Example 3.2
  ($n = 3, r = 2$).
- **Proposition 3.3**: $g_j t_i = t_{s_j(i)} g_j$ and
  $g_j f = (s_j \cdot f) g_j$ (plus an explicit counterexample in `n = 4, r = 2` for the index
  transposition typo $t_{s_i(j)}$ in the printed statement).
- **Lemma 3.4**: $g_k B'_{i,j} = B'_{s_k(i), s_k(j)} g_k$ and
  $T_k B'_{i,j} = B'_{s_k(i), s_k(j)} T_k + (B'_{s_k(i), s_k(j)} - B'_{i,j}) B'_{k,k+1}$.
- **Proposition 3.5**: $g_i^2 = 1 + (q - q^{-1}) e_i g_i$ and
  invertibility of $g_i$.
- **Proposition 3.6**: distant commutation $g_i g_j = g_j g_i$
  ($|i - j| > 1$) and braid relation $g_i g_{i+1} g_i = g_{i+1} g_i g_{i+1}$.
- Matsumoto elements $g_w$ (`gw`), **Lemma 3.7**, and **Lemma 3.8**: Bruhat-triangular expansion
  $g_w \in T_w + \sum_{w' < w} R[t_1, \ldots, t_n] T_{w'}$.
- **Theorem 3.9**: $R$-basis
  $\{t_1^{c_1} \cdots t_n^{c_n} g_w\}$ (`gMonomialBasis`).
- **Corollary 3.10**: $R$-basis $\{b_k g_w\}$ (`gIdempotentBasis`).

## Source correspondence

- `arXiv:2308.10387`, Section 3 (`main.tex:989-1258`): `\label{BiBi'}`,
  Example 3.2, Proposition 3.3, Lemma 3.4,
  Proposition 3.5, Proposition 3.6,
  Lemma 3.7, Lemma 3.8, Theorem 3.9, Corollary 3.10.

## Formalization Notes

- In Proposition 3.3 (`\label{actiongi}`, `main.tex:1041`), the displayed formula prints
  $g_j t_i = t_{s_i(j)} g_j$ instead of $g_j t_i = t_{s_j(i)} g_j$ (cf. Theorem 3.11(3),
  `main.tex:1271`, and the proof at `main.tex:1060`). The corrected identity is proved in
  `g_mul_t`, and the literal typo is refuted by `actiongi_typo_counterexample` for $n = 4, r = 2$.
- In Lemma 3.4 (`\label{lem:relations}`, `main.tex:1090-1093`), the proof omits the leading minus
  sign in $w \cdot B'_{i,j}$ (the lemma statements `\label{gkBij}` and `\label{TkBij}` are
  unaffected).
- In Proposition 3.6(2) (`\label{prop:braid}`, `main.tex:1122`), the range is printed as
  $1 \le i \le n - 1$ rather than $1 \le i \le n - 2$ (where $g_{i+1}$ is defined).
-/

public section

namespace Papers.arxiv_2308_10387

open Polynomial MvPolynomial TauCeti TauCeti.BraidGroup

section YokonumaElements

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

/-- The element $B'_{i,j} = -(q - q^{-1}) \sum_{k_i < k_j} b_k$ viewed inside
$R[t_1, \ldots, t_n]$ (`main.tex:993`). -/
noncomputable def B'Sub (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (i j : Fin n) : ↥(polySubalgebra q u hΔ n) :=
  -(((q : R) - ↑q⁻¹) •
    ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k i < k j), bSub q u hΔ k)

/-- The element $B'_{i,j} = -(q - q^{-1}) \sum_{k_i < k_j} b_k \in \mathcal{H}_{n,r}$
(`main.tex:993`). -/
noncomputable def B' (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (i j : Fin n) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  B'Sub q u hΔ i j

theorem B'Sub_def (i j : Fin n) :
    B'Sub q u hΔ i j =
      -(((q : R) - ↑q⁻¹) •
        ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k i < k j), bSub q u hΔ k) := by
  rfl

theorem B'_def (i j : Fin n) :
    B' q u hΔ i j =
      -(((q : R) - ↑q⁻¹) •
        ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k i < k j), b q u hΔ k) := by
  change (polySubalgebra q u hΔ n).val (B'Sub q u hΔ i j) = _
  rw [B'Sub_def, map_neg, map_smul, map_sum]
  exact congrArg (-(((q : R) - ↑q⁻¹) • ·)) (Finset.sum_congr rfl fun k _ ↦ coe_bSub k)

@[simp]
theorem coe_B'Sub (i j : Fin n) :
    ((B'Sub q u hΔ i j : ↥(polySubalgebra q u hΔ n)) :
      ModifiedArikiKoikeAlgebra R q u hΔ n) = B' q u hΔ i j := by
  rfl

theorem B'_mem_polySubalgebra (i j : Fin n) :
    B' q u hΔ i j ∈ polySubalgebra q u hΔ n :=
  (B'Sub q u hΔ i j).2

/-- The idempotent $e_i = \sum_{k_i = k_{i+1}} b_k$ viewed inside $R[t_1, \ldots, t_n]$
(`main.tex:1001`). -/
noncomputable def eSub (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (i : Fin (n - 1)) : ↥(polySubalgebra q u hΔ n) :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
    bSub q u hΔ k

/-- The idempotent $e_i = \sum_{k_i = k_{i+1}} b_k \in \mathcal{H}_{n,r}$ (`main.tex:1001`). -/
noncomputable def e (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (i : Fin (n - 1)) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  eSub q u hΔ i

theorem eSub_def (i : Fin (n - 1)) :
    eSub q u hΔ i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
        bSub q u hΔ k := by
  rfl

theorem e_def (i : Fin (n - 1)) :
    e q u hΔ i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)),
        b q u hΔ k := by
  change (polySubalgebra q u hΔ n).val (eSub q u hΔ i) = _
  rw [eSub_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ coe_bSub k

@[simp]
theorem coe_eSub (i : Fin (n - 1)) :
    ((eSub q u hΔ i : ↥(polySubalgebra q u hΔ n)) :
      ModifiedArikiKoikeAlgebra R q u hΔ n) = e q u hΔ i := by
  rfl

theorem e_mem_polySubalgebra (i : Fin (n - 1)) :
    e q u hΔ i ∈ polySubalgebra q u hΔ n :=
  (eSub q u hΔ i).2

/-- The Yokonuma-Hecke-like generator $g_i = T_i + B'_{i,i+1}$ (`\label{eq:giTi}`,
`main.tex:1008`). -/
noncomputable def g (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (i : Fin (n - 1)) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  T q u hΔ i + B' q u hΔ (strand i) (strandSucc i)

theorem g_def (i : Fin (n - 1)) :
    g q u hΔ i = T q u hΔ i + B' q u hΔ (strand i) (strandSucc i) := by
  rfl

/-- Equation (`\label{BiBi'}`, `main.tex:997`): $-(t_i - t_{i+1}) B'_{i,i+1} = B_i$. -/
theorem neg_t_sub_t_mul_B' (i : Fin (n - 1)) :
    -((t q u hΔ (strand i) - t q u hΔ (strandSucc i)) *
        B' q u hΔ (strand i) (strandSucc i)) = B q u hΔ i := by
  rw [B'_def, mul_neg, neg_neg, mul_smul_comm, Finset.mul_sum, B_eq_sum_b]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_mul, t_mul_b, t_mul_b, ← sub_smul]

/-- Helper for multiplying filtered sums of orthogonal idempotents $b_k$. -/
theorem sum_b_mul_sum_b (P Q : (Fin n → Fin r) → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ k ∈ Finset.univ.filter P, b q u hΔ k) * (∑ k ∈ Finset.univ.filter Q, b q u hΔ k) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ P k ∧ Q k), b q u hΔ k := by
  rw [Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.univ.filter P,
      b q u hΔ k * ∑ k' ∈ Finset.univ.filter Q, b q u hΔ k' =
        if Q k then b q u hΔ k else 0 := by
    intro k _
    rw [Finset.mul_sum]
    by_cases hQ : Q k
    · simp only [hQ, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · exact b_mul_self k
      · intro k' _ hne
        exact b_mul_b_of_ne hne.symm
      · intro hmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hQ⟩) hmem
    · simp only [hQ, ↓reduceIte]
      refine Finset.sum_eq_zero fun k' hk' ↦ ?_
      have hne : k ≠ k' := fun h ↦ hQ (h ▸ (Finset.mem_filter.mp hk').2)
      exact b_mul_b_of_ne hne
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]

@[simp]
theorem e_mul_self (i : Fin (n - 1)) : e q u hΔ i * e q u hΔ i = e q u hΔ i := by
  rw [e_def, sum_b_mul_sum_b]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp

theorem B'_mul_B'_swap (i j : Fin n) : B' q u hΔ j i * B' q u hΔ i j = 0 := by
  rw [B'_def, B'_def, neg_mul_neg, smul_mul_smul_comm, sum_b_mul_sum_b]
  have hemp : Finset.univ.filter (fun k : Fin n → Fin r ↦ k j < k i ∧ k i < k j) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h₁, h₂⟩
    exact lt_asymm h₁ h₂
  rw [hemp, Finset.sum_empty, smul_zero]

theorem e_mul_B' (i : Fin (n - 1)) :
    e q u hΔ i * B' q u hΔ (strand i) (strandSucc i) = 0 := by
  rw [e_def, B'_def, mul_neg, mul_smul_comm, sum_b_mul_sum_b]
  have hemp : Finset.univ.filter
      (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i) ∧ k (strand i) < k (strandSucc i)) =
      ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨heq, hlt⟩
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  rw [hemp, Finset.sum_empty, smul_zero, neg_zero]

theorem B'_mul_e (i : Fin (n - 1)) :
    B' q u hΔ (strand i) (strandSucc i) * e q u hΔ i = 0 := by
  rw [mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) (e_mem_polySubalgebra i),
    e_mul_B']

/-- Decomposition $1 = e_i + \sum_{k_i < k_{i+1}} b_k + \sum_{k_{i+1} < k_i} b_k$,
equivalently $(q - q^{-1}) e_i = (q - q^{-1}) + B'_{i,i+1} + B'_{i+1,i}$ (`main.tex:1110-1111`). -/
theorem smul_e_eq_sub_B' (i : Fin (n - 1)) :
    ((q : R) - ↑q⁻¹) • e q u hΔ i =
      algebraMap R _ ((q : R) - ↑q⁻¹) +
        B' q u hΔ (strand i) (strandSucc i) + B' q u hΔ (strandSucc i) (strand i) := by
  have hsplit : (1 : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      e q u hΔ i +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) < k (strandSucc i)),
          b q u hΔ k +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strandSucc i) < k (strand i)),
          b q u hΔ k := by
    rw [← sum_b (q := q) (u := u) (hΔ := hΔ) (n := n), e_def]
    have hdisj₁ : Disjoint
        (Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i)))
        (Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) < k (strandSucc i))) :=
      Finset.disjoint_filter.mpr fun k _ heq hlt ↦ (heq ▸ hlt).false
    have hdisj₂ : Disjoint
        ((Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) = k (strandSucc i))) ∪
          (Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strand i) < k (strandSucc i))))
        (Finset.univ.filter (fun k : Fin n → Fin r ↦ k (strandSucc i) < k (strand i))) := by
      refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
      have hlt₂ := (Finset.mem_filter.mp hk₂).2
      rcases Finset.mem_union.mp hk₁ with h₁ | h₁
      · exact (lt_irrefl _) ((Finset.mem_filter.mp h₁).2 ▸ hlt₂)
      · exact lt_asymm (Finset.mem_filter.mp h₁).2 hlt₂
    rw [← Finset.sum_union hdisj₁, ← Finset.sum_union hdisj₂]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy (k (strand i)) (k (strandSucc i)) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hsmul := congrArg (((q : R) - ↑q⁻¹) • ·) hsplit
  rw [smul_add, smul_add, Algebra.smul_def, mul_one] at hsmul
  rw [B'_def, B'_def]
  rw [hsmul]
  abel

/-- Action of $\mathfrak{S}(n)$ on $B'_{i,j}$: $w \cdot B'_{i,j} = B'_{w(i), w(j)}$
(`main.tex:1090-1093`, with the minus sign restored from `main.tex:993`). -/
theorem symNPolyAction_B'Sub (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    symNPolyAction q u hΔ n w (B'Sub q u hΔ i j) = B'Sub q u hΔ (w i) (w j) := by
  rw [B'Sub_def, B'Sub_def, map_neg, map_smul, map_sum]
  congr 2
  simp_rw [symNPolyAction_bSub]
  refine Finset.sum_bij (fun k _ ↦ placePerm w k) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, by simpa [placePerm_apply] using hk.2⟩
  · intro k₁ _ k₂ _ heq
    funext m
    have h := congrFun heq (w m)
    simpa [placePerm_apply] using h
  · intro k hk
    refine ⟨placePerm w⁻¹ k, ?_, by funext m; simp [placePerm_apply]⟩
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, by simpa [placePerm_apply] using hk.2⟩

/-- Action of $\mathfrak{S}(n)$ on $e_i$: $s_i \cdot e_i = e_i$. -/
theorem symNPolyAction_transposition_eSub (i : Fin (n - 1)) :
    symNPolyAction q u hΔ n (transposition i) (eSub q u hΔ i) = eSub q u hΔ i := by
  rw [eSub_def, map_sum]
  simp_rw [symNPolyAction_bSub]
  refine Finset.sum_bij (fun k _ ↦ placePerm (transposition i) k) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [placePerm_transposition_strand, placePerm_transposition_strandSucc]
    exact hk.2.symm
  · intro k₁ _ k₂ _ heq
    have := congrArg (placePerm (transposition i)) heq
    simpa [placePerm_transposition_self] using this
  · intro k hk
    refine ⟨placePerm (transposition i) k, ?_, placePerm_transposition_self i k⟩
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [placePerm_transposition_strand, placePerm_transposition_strandSucc]
    exact hk.2.symm

private theorem transposition_apply_of_ne {n : ℕ} (j : Fin (n - 1)) {i : Fin n}
    (h₁ : i ≠ strand j) (h₂ : i ≠ strandSucc j) :
    transposition j i = i := by
  rw [transposition_eq_swap]
  exact Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- Explicit formulas for $B'_{12}, B'_{13}, B'_{23}$, $e_1, e_2$, and $g_1, g_2$ when
$n = 3$ and $r = 2$. -/
theorem example_n3_r2 {q : Rˣ} {u : Fin 2 → R} {hΔ : IsUnit (vandermondeDet u)} :
    B' q u hΔ (n := 3) 0 1 =
      -(((q : R) - ↑q⁻¹) • (b q u hΔ ![0, 1, 0] + b q u hΔ ![0, 1, 1])) ∧
    B' q u hΔ (n := 3) 0 2 =
      -(((q : R) - ↑q⁻¹) • (b q u hΔ ![0, 0, 1] + b q u hΔ ![0, 1, 1])) ∧
    B' q u hΔ (n := 3) 1 2 =
      -(((q : R) - ↑q⁻¹) • (b q u hΔ ![0, 0, 1] + b q u hΔ ![1, 0, 1])) ∧
    e q u hΔ (n := 3) 0 =
      b q u hΔ ![0, 0, 0] + b q u hΔ ![0, 0, 1] + b q u hΔ ![1, 1, 0] + b q u hΔ ![1, 1, 1] ∧
    e q u hΔ (n := 3) 1 =
      b q u hΔ ![0, 0, 0] + b q u hΔ ![1, 0, 0] + b q u hΔ ![0, 1, 1] + b q u hΔ ![1, 1, 1] ∧
    g q u hΔ (n := 3) 0 = T q u hΔ 0 + B' q u hΔ 0 1 ∧
    g q u hΔ (n := 3) 1 = T q u hΔ 1 + B' q u hΔ 1 2 := by
  have hst0 : strand (n := 3) 0 = 0 := Fin.ext (val_strand (n := 3) 0)
  have hss0 : strandSucc (n := 3) 0 = 1 := Fin.ext (val_strandSucc (n := 3) 0)
  have hst1 : strand (n := 3) 1 = 1 := Fin.ext (val_strand (n := 3) 1)
  have hss1 : strandSucc (n := 3) 1 = 2 := Fin.ext (val_strandSucc (n := 3) 1)
  have hfin : ∀ P : (Fin 3 → Fin 2) → Prop, [DecidablePred P] →
      (∑ k ∈ Finset.univ.filter P, b q u hΔ k) =
        (if P ![0, 0, 0] then b q u hΔ ![0, 0, 0] else 0) +
        (if P ![0, 0, 1] then b q u hΔ ![0, 0, 1] else 0) +
        (if P ![0, 1, 0] then b q u hΔ ![0, 1, 0] else 0) +
        (if P ![0, 1, 1] then b q u hΔ ![0, 1, 1] else 0) +
        (if P ![1, 0, 0] then b q u hΔ ![1, 0, 0] else 0) +
        (if P ![1, 0, 1] then b q u hΔ ![1, 0, 1] else 0) +
        (if P ![1, 1, 0] then b q u hΔ ![1, 1, 0] else 0) +
        (if P ![1, 1, 1] then b q u hΔ ![1, 1, 1] else 0) := by
    intro P _
    let l : List (Fin 3 → Fin 2) :=
      [![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
       ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]
    have hnodup : l.Nodup := by decide
    have hmem : ∀ k : Fin 3 → Fin 2, k ∈ l := by
      intro k
      have hk : k = ![k 0, k 1, k 2] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hk]
      rcases Fin.eq_zero_or_eq_succ (k 0) with h0 | ⟨a0, h0⟩ <;>
        rcases Fin.eq_zero_or_eq_succ (k 1) with h1 | ⟨a1, h1⟩ <;>
        rcases Fin.eq_zero_or_eq_succ (k 2) with h2 | ⟨a2, h2⟩ <;>
        (try simp only [Fin.eq_zero a0] at h0) <;>
        (try simp only [Fin.eq_zero a1] at h1) <;>
        (try simp only [Fin.eq_zero a2] at h2) <;>
        simp [h0, h1, h2, l]
    have huniv : (Finset.univ : Finset (Fin 3 → Fin 2)) = l.toFinset := by
      ext k; simp [hmem k]
    rw [Finset.sum_filter, huniv, List.sum_toFinset _ hnodup]
    simp only [l, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [B'_def, hfin]; simp
  · rw [B'_def, hfin]; simp
  · rw [B'_def, hfin]; simp
  · rw [e_def, hfin, hst0, hss0]; simp
  · rw [e_def, hfin, hst1, hss1]; simp; abel
  · rw [g_def, hst0, hss0]
  · rw [g_def, hst1, hss1]

/-- Commutation relation between Yokonuma-Hecke-like generators $g_j$ and $t_i$:
$g_j t_i = t_{s_j(i)} g_j$. -/
theorem g_mul_t (j : Fin (n - 1)) (i : Fin n) :
    g q u hΔ j * t q u hΔ i = t q u hΔ (transposition j i) * g q u hΔ j := by
  by_cases hi₁ : i = strand j
  · subst hi₁
    rw [transposition_apply_strand, g_def, add_mul, T_mul_t_strand,
      ← neg_t_sub_t_mul_B' j, sub_mul, neg_sub]
    have hcomm : B' q u hΔ (strand j) (strandSucc j) * t q u hΔ (strand j) =
        t q u hΔ (strand j) * B' q u hΔ (strand j) (strandSucc j) :=
      mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) (t_mem_polySubalgebra _)
    rw [hcomm, mul_add]
    abel
  · by_cases hi₂ : i = strandSucc j
    · subst hi₂
      rw [transposition_apply_strandSucc, g_def, add_mul, T_mul_t_strandSucc,
        ← neg_t_sub_t_mul_B' j, sub_neg_eq_add, sub_mul]
      have hcomm : B' q u hΔ (strand j) (strandSucc j) * t q u hΔ (strandSucc j) =
          t q u hΔ (strandSucc j) * B' q u hΔ (strand j) (strandSucc j) :=
        mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) (t_mem_polySubalgebra _)
      rw [hcomm, mul_add]
      abel
    · rw [transposition_apply_of_ne j hi₁ hi₂, g_def, add_mul, mul_add,
        T_t_comm hi₁ hi₂,
        mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) (t_mem_polySubalgebra i)]

/-- For any $f \in R[t_1, \ldots, t_n]$ and $1 \le j \le n - 1$, $g_j f = (s_j \cdot f) g_j$. -/
theorem g_mul_poly (j : Fin (n - 1)) (a : ↥(polySubalgebra q u hΔ n)) :
    g q u hΔ j * (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      ((symNPolyAction q u hΔ n (transposition j) a : ↥(polySubalgebra q u hΔ n)) :
        ModifiedArikiKoikeAlgebra R q u hΔ n) * g q u hΔ j := by
  obtain ⟨f, rfl⟩ := polyEvalSubalgebraHom_surjective a
  rw [coe_polyEvalSubalgebraHom, symNPolyAction_polyEvalSubalgebraHom, coe_polyEvalSubalgebraHom]
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, polyEvalHom_C, Algebra.commutes]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, map_add, mul_add, add_mul, hp₁, hp₂]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X, polyEvalHom_X, polyEvalHom_X,
      ← mul_assoc, hp, mul_assoc, g_mul_t, ← mul_assoc]

/-- Action of $g_j$ on the orthogonal idempotents: $g_j b_k = b_{s_j \cdot k} g_j$. -/
theorem g_mul_b (j : Fin (n - 1)) (k : Fin n → Fin r) :
    g q u hΔ j * b q u hΔ k = b q u hΔ (placePerm (transposition j) k) * g q u hΔ j := by
  simpa only [coe_bSub, symNPolyAction_bSub] using g_mul_poly j (bSub q u hΔ k)

/-- Commutativity of $g_i$ and $e_i$ (`main.tex:1291`). -/
theorem g_mul_e (i : Fin (n - 1)) :
    g q u hΔ i * e q u hΔ i = e q u hΔ i * g q u hΔ i := by
  simpa only [coe_eSub, symNPolyAction_transposition_eSub] using g_mul_poly i (eSub q u hΔ i)

/-- Commutation relation $g_k B'_{i,j} = B'_{s_k(i), s_k(j)} g_k$. -/
theorem g_mul_B' (k : Fin (n - 1)) (i j : Fin n) :
    g q u hΔ k * B' q u hΔ i j =
      B' q u hΔ (transposition k i) (transposition k j) * g q u hΔ k := by
  simpa only [coe_B'Sub, symNPolyAction_B'Sub] using g_mul_poly k (B'Sub q u hΔ i j)

/-- Commutation relation
$T_k B'_{i,j} = B'_{s_k(i), s_k(j)} T_k + (B'_{s_k(i), s_k(j)} - B'_{i,j}) B'_{k,k+1}$. -/
theorem T_mul_B' (k : Fin (n - 1)) (i j : Fin n) :
    T q u hΔ k * B' q u hΔ i j =
      B' q u hΔ (transposition k i) (transposition k j) * T q u hΔ k +
        (B' q u hΔ (transposition k i) (transposition k j) - B' q u hΔ i j) *
          B' q u hΔ (strand k) (strandSucc k) := by
  have h := g_mul_B' (q := q) (u := u) (hΔ := hΔ) k i j
  rw [g_def, add_mul, mul_add] at h
  have hcomm : B' q u hΔ (strand k) (strandSucc k) * B' q u hΔ i j =
      B' q u hΔ i j * B' q u hΔ (strand k) (strandSucc k) :=
    mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) (B'_mem_polySubalgebra _ _)
  rw [hcomm] at h
  rw [sub_mul]
  calc
    T q u hΔ k * B' q u hΔ i j
      = (T q u hΔ k * B' q u hΔ i j + B' q u hΔ i j * B' q u hΔ (strand k) (strandSucc k)) -
          B' q u hΔ i j * B' q u hΔ (strand k) (strandSucc k) := (add_sub_cancel_right _ _).symm
    _ = _ := by rw [h]; abel

/-- Yokonuma-Hecke-like quadratic relation $g_i^2 = 1 + (q - q^{-1}) e_i g_i$. -/
theorem g_mul_self (i : Fin (n - 1)) :
    g q u hΔ i * g q u hΔ i = 1 + ((q : R) - ↑q⁻¹) • (e q u hΔ i * g q u hΔ i) := by
  have heT : e q u hΔ i * T q u hΔ i = e q u hΔ i * g q u hΔ i := by
    rw [g_def, mul_add, e_mul_B', add_zero]
  have hT_B' := T_mul_B' (q := q) (u := u) (hΔ := hΔ) i (strand i) (strandSucc i)
  rw [transposition_apply_strand, transposition_apply_strandSucc, sub_mul,
    B'_mul_B'_swap (strand i) (strandSucc i), zero_sub] at hT_B'
  have hsmul_e := smul_e_eq_sub_B' (q := q) (u := u) (hΔ := hΔ) i
  calc
    g q u hΔ i * g q u hΔ i
      = T q u hΔ i * T q u hΔ i + T q u hΔ i * B' q u hΔ (strand i) (strandSucc i) +
          B' q u hΔ (strand i) (strandSucc i) * T q u hΔ i +
          B' q u hΔ (strand i) (strandSucc i) * B' q u hΔ (strand i) (strandSucc i) := by
        rw [g_def, add_mul, mul_add, mul_add]; abel
    _ = (algebraMap R _ ((q : R) - ↑q⁻¹) * T q u hΔ i + 1) +
          (B' q u hΔ (strandSucc i) (strand i) * T q u hΔ i +
            -(B' q u hΔ (strand i) (strandSucc i) * B' q u hΔ (strand i) (strandSucc i))) +
          B' q u hΔ (strand i) (strandSucc i) * T q u hΔ i +
          B' q u hΔ (strand i) (strandSucc i) * B' q u hΔ (strand i) (strandSucc i) := by
        rw [T_mul_self, hT_B', Algebra.smul_def]
    _ = 1 + (algebraMap R _ ((q : R) - ↑q⁻¹) +
          B' q u hΔ (strand i) (strandSucc i) + B' q u hΔ (strandSucc i) (strand i)) *
          T q u hΔ i := by
        rw [add_mul, add_mul]; abel
    _ = 1 + ((q : R) - ↑q⁻¹) • (e q u hΔ i * T q u hΔ i) := by
        rw [← hsmul_e, smul_mul_assoc]
    _ = 1 + ((q : R) - ↑q⁻¹) • (e q u hΔ i * g q u hΔ i) := by
        rw [heT]

/-- Explicit inverse of $g_i$: $g_i^{-1} = g_i - (q - q^{-1}) e_i$. -/
noncomputable def gUnit (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (i : Fin (n - 1)) : (ModifiedArikiKoikeAlgebra R q u hΔ n)ˣ where
  val := g q u hΔ i
  inv := g q u hΔ i - ((q : R) - ↑q⁻¹) • e q u hΔ i
  val_inv := by
    rw [mul_sub, mul_smul_comm, g_mul_self, g_mul_e]
    abel
  inv_val := by
    rw [sub_mul, smul_mul_assoc, g_mul_self]
    abel

@[simp]
theorem coe_gUnit (i : Fin (n - 1)) : (gUnit q u hΔ i : ModifiedArikiKoikeAlgebra R q u hΔ n) =
    g q u hΔ i := by
  rfl

theorem coe_gUnit_inv (i : Fin (n - 1)) :
    (((gUnit q u hΔ i)⁻¹ : (ModifiedArikiKoikeAlgebra R q u hΔ n)ˣ) :
        ModifiedArikiKoikeAlgebra R q u hΔ n) =
      g q u hΔ i - ((q : R) - ↑q⁻¹) • e q u hΔ i := by
  rfl

theorem isUnit_g (i : Fin (n - 1)) : IsUnit (g q u hΔ i) :=
  ⟨gUnit q u hΔ i, rfl⟩

/-- Counterexample to the index-transposed relation $g_j t_i = t_{s_i(j)} g_j$: in
$\mathcal{H}_{4,2}(\mathbb{Q}, 1, 0, 1)$, taking $j = 1$ (`0 : Fin 3`, swapping strands 1 and 2)
and $i = 3$ (`2 : Fin 4`, fixed by $s_1$, whereas $s_3(1) = 1$), we have
$g_1 t_3 = t_3 g_1 \ne t_1 g_1 = t_{s_3(1)} g_1$. -/
theorem actiongi_typo_counterexample :
    let q : ℚˣ := 1
    let u : Fin 2 → ℚ := ![0, 1]
    have hΔ : IsUnit (vandermondeDet u) := by
      have h : vandermondeDet u = 1 := by
        rw [vandermondeDet_eq_prod, Fin.prod_univ_two]
        have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
        have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
        rw [h0, h1]
        norm_num [u]
      rw [h]
      exact isUnit_one
    g q u hΔ (n := 4) 0 * t q u hΔ (n := 4) 2 ≠
      t q u hΔ (n := 4) (transposition (2 : Fin 3) (0 : Fin 4)) * g q u hΔ (n := 4) 0 := by
  intro q u hΔ heq
  have htrue := g_mul_t (q := q) (u := u) (hΔ := hΔ) (n := 4) 0 2
  have hfix : transposition (0 : Fin 3) (2 : Fin 4) = 2 := by
    apply Fin.ext
    rw [val_transposition_apply]
    simp
  have hfix' : transposition (2 : Fin 3) (0 : Fin 4) = 0 := by
    apply Fin.ext
    rw [val_transposition_apply]
    simp
  rw [hfix] at htrue
  rw [hfix'] at heq
  have ht_eq : t q u hΔ (n := 4) 2 * g q u hΔ (n := 4) 0 =
      t q u hΔ (n := 4) 0 * g q u hΔ (n := 4) 0 := htrue.symm.trans heq
  have ht20 : t q u hΔ (n := 4) 2 = t q u hΔ (n := 4) 0 :=
    (isUnit_g (q := q) (u := u) (hΔ := hΔ) (n := 4) 0).mul_left_inj.mp ht_eq
  let k : Fin 4 → Fin 2 := ![0, 0, 1, 0]
  have hrep := congrFun (LinearMap.congr_fun
    (congrArg (regularRep q u hΔ 4) ht20) (fun _ ↦ (1 : ℚ))) (k, 1)
  simp only [regularRep_t_apply, mul_one] at hrep
  norm_num [u, k] at hrep

/-- Far commutativity $g_i g_j = g_j g_i$ for $|i - j| > 1$. -/
theorem g_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    g q u hΔ i * g q u hΔ j = g q u hΔ j * g q u hΔ i := by
  have hi_ne_j : strand i ≠ strand j := by
    intro heq; have := congrArg Fin.val heq; rw [val_strand, val_strand] at this; omega
  have hi_ne_js : strand i ≠ strandSucc j := by
    intro heq; have := congrArg Fin.val heq; rw [val_strand, val_strandSucc] at this; omega
  have his_ne_j : strandSucc i ≠ strand j := by
    intro heq; have := congrArg Fin.val heq; rw [val_strandSucc, val_strand] at this; omega
  have his_ne_js : strandSucc i ≠ strandSucc j := by
    intro heq; have := congrArg Fin.val heq; rw [val_strandSucc, val_strandSucc] at this; omega
  have hTi_Bj : T q u hΔ i * B' q u hΔ (strand j) (strandSucc j) =
      B' q u hΔ (strand j) (strandSucc j) * T q u hΔ i := by
    have h1 := T_mul_B' (q := q) (u := u) (hΔ := hΔ) i (strand j) (strandSucc j)
    rw [transposition_apply_of_ne i hi_ne_j.symm his_ne_j.symm,
      transposition_apply_of_ne i hi_ne_js.symm his_ne_js.symm, sub_self, zero_mul, add_zero] at h1
    exact h1
  have hTj_Bi : T q u hΔ j * B' q u hΔ (strand i) (strandSucc i) =
      B' q u hΔ (strand i) (strandSucc i) * T q u hΔ j := by
    have h1 := T_mul_B' (q := q) (u := u) (hΔ := hΔ) j (strand i) (strandSucc i)
    rw [transposition_apply_of_ne j hi_ne_j hi_ne_js,
      transposition_apply_of_ne j his_ne_j his_ne_js, sub_self, zero_mul, add_zero] at h1
    exact h1
  have hBB : B' q u hΔ (strand i) (strandSucc i) * B' q u hΔ (strand j) (strandSucc j) =
      B' q u hΔ (strand j) (strandSucc j) * B' q u hΔ (strand i) (strandSucc i) :=
    mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) (B'_mem_polySubalgebra _ _)
  rw [g_def, g_def, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, T_comm h, hTi_Bj, hTj_Bi,
    hBB]
  abel

/-- Adjacent braid relation $g_i g_{i+1} g_i = g_{i+1} g_i g_{i+1}$ for $i + 1 = j$. -/
theorem g_braid {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    g q u hΔ i * g q u hΔ j * g q u hΔ i = g q u hΔ j * g q u hΔ i * g q u hΔ j := by
  let a : Fin n := strand i
  let b_st : Fin n := strandSucc i
  let c : Fin n := strandSucc j
  have hbj : strand j = b_st := strand_eq_strandSucc_of_succ hij
  have hab : a ≠ b_st := strand_ne_strandSucc i
  have hbc : b_st ≠ c := hbj ▸ strand_ne_strandSucc j
  have hac : a ≠ c := strand_ne_strandSucc_of_succ hij
  have hsi_a : transposition i a = b_st := transposition_apply_strand i
  have hsi_b : transposition i b_st = a := transposition_apply_strandSucc i
  have hsi_c : transposition i c = c := transposition_apply_of_ne i hac.symm hbc.symm
  have hsj_a : transposition j a = a :=
    transposition_apply_of_ne j (hbj ▸ hab) hac
  have hsj_b : transposition j b_st = c := hbj ▸ transposition_apply_strand j
  have hsj_c : transposition j c = b_st := hbj ▸ transposition_apply_strandSucc j
  let B12 := B' q u hΔ a b_st
  let B23 := B' q u hΔ b_st c
  let B13 := B' q u hΔ a c
  have hgi : g q u hΔ i = T q u hΔ i + B12 := g_def i
  have hgj : g q u hΔ j = T q u hΔ j + B23 := by rw [g_def, hbj]
  have hcomm_12_23 : B12 * B23 = B23 * B12 :=
    mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) (B'_mem_polySubalgebra _ _)
  have hcomm_12_13 : B12 * B13 = B13 * B12 :=
    mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) (B'_mem_polySubalgebra _ _)
  have hcomm_23_13 : B23 * B13 = B13 * B23 :=
    mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) (B'_mem_polySubalgebra _ _)
  -- Step 1: reduce to `g_i g_j T_i = T_j g_i g_j` (`\label{eq:braid}`, `main.tex:1134-1141`).
  have hkey : g q u hΔ i * g q u hΔ j * T q u hΔ i = T q u hΔ j * (g q u hΔ i * g q u hΔ j) := by
    have hTi_B23 : T q u hΔ i * B23 = B13 * T q u hΔ i + (B13 - B23) * B12 := by
      simpa [B23, B13, B12, hsi_b, hsi_c] using T_mul_B' (q := q) (u := u) (hΔ := hΔ) i b_st c
    have hTj_B12 : T q u hΔ j * B12 = B13 * T q u hΔ j + (B13 - B12) * B23 := by
      simpa [B12, B13, B23, hsj_a, hsj_b, hbj] using T_mul_B' (q := q) (u := u) (hΔ := hΔ) j a b_st
    have hTj_B13 : T q u hΔ j * B13 = B12 * T q u hΔ j + (B12 - B13) * B23 := by
      simpa [B13, B12, B23, hsj_a, hsj_c, hbj] using T_mul_B' (q := q) (u := u) (hΔ := hΔ) j a c
    -- Equation (`\label{eq:ggT}`, `main.tex:1144`)
    have hLHS : g q u hΔ i * g q u hΔ j * T q u hΔ i =
        T q u hΔ i * T q u hΔ j * T q u hΔ i + B12 * T q u hΔ j * T q u hΔ i +
          (((q : R) - ↑q⁻¹) • B13 + B12 * B13) * T q u hΔ i + B13 := by
      calc
        g q u hΔ i * g q u hΔ j * T q u hΔ i
          = (T q u hΔ i + B12) * (T q u hΔ j + B23) * T q u hΔ i := by rw [hgi, hgj]
        _ = T q u hΔ i * T q u hΔ j * T q u hΔ i + B12 * T q u hΔ j * T q u hΔ i +
              (T q u hΔ i * B23) * T q u hΔ i + B12 * B23 * T q u hΔ i := by
            simp only [add_mul, mul_add, mul_assoc]; abel
        _ = T q u hΔ i * T q u hΔ j * T q u hΔ i + B12 * T q u hΔ j * T q u hΔ i +
              B13 * (T q u hΔ i * T q u hΔ i) + (B13 - B23) * B12 * T q u hΔ i +
              B12 * B23 * T q u hΔ i := by
            rw [hTi_B23, add_mul, mul_assoc B13]; abel
        _ = T q u hΔ i * T q u hΔ j * T q u hΔ i + B12 * T q u hΔ j * T q u hΔ i +
              B13 * (((q : R) - ↑q⁻¹) • T q u hΔ i + 1) +
              (B13 * B12 - B23 * B12 + B12 * B23) * T q u hΔ i := by
            rw [T_mul_self, sub_mul, add_mul, sub_mul]; abel
        _ = _ := by
            rw [mul_add, mul_one, mul_smul_comm, ← smul_mul_assoc, hcomm_12_23,
              sub_add_cancel, hcomm_12_13, add_mul]
            abel
    -- Symmetry `s_j · (B'_{13} B'_{12}) = B'_{13} B'_{12}` (`main.tex:1164-1167`)
    have hTj_B13_B12 : T q u hΔ j * (B13 * B12) = (B13 * B12) * T q u hΔ j := by
      have hfix : symNPolyAction q u hΔ n (transposition j)
          (B'Sub q u hΔ a c * B'Sub q u hΔ a b_st) =
          B'Sub q u hΔ a c * B'Sub q u hΔ a b_st := by
        rw [map_mul, symNPolyAction_B'Sub, symNPolyAction_B'Sub, hsj_a, hsj_b, hsj_c, mul_comm]
      simpa only [Subalgebra.coe_mul, coe_B'Sub] using
        T_mul_eq_mul_T_of_symN_fixed j (B'Sub q u hΔ a c * B'Sub q u hΔ a b_st) hfix
    -- Identity `A = 0` (`main.tex:1182-1190`)
    have hA : ((q : R) - ↑q⁻¹) • B13 - B12 * B23 + B13 * B23 + B13 * B12 = 0 := by
      have h1 : ((q : R) - ↑q⁻¹) • B13 = -(((q : R) - ↑q⁻¹) ^ 2 •
          ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k a < k c), b q u hΔ k) := by
        rw [show B13 = B' q u hΔ a c from rfl, B'_def, smul_neg, smul_smul, pow_two]
      have h2 : B12 * B23 = ((q : R) - ↑q⁻¹) ^ 2 •
          ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k a < k b_st ∧ k b_st < k c),
            b q u hΔ k := by
        rw [show B12 = B' q u hΔ a b_st from rfl, show B23 = B' q u hΔ b_st c from rfl,
          B'_def, B'_def, neg_mul_neg, smul_mul_smul_comm, pow_two, sum_b_mul_sum_b]
      have h3 : B13 * B23 = ((q : R) - ↑q⁻¹) ^ 2 •
          ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k a < k c ∧ k b_st < k c),
            b q u hΔ k := by
        rw [show B13 = B' q u hΔ a c from rfl, show B23 = B' q u hΔ b_st c from rfl,
          B'_def, B'_def, neg_mul_neg, smul_mul_smul_comm, pow_two, sum_b_mul_sum_b]
      have h4 : B13 * B12 = ((q : R) - ↑q⁻¹) ^ 2 •
          ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k a < k c ∧ k a < k b_st),
            b q u hΔ k := by
        rw [show B13 = B' q u hΔ a c from rfl, show B12 = B' q u hΔ a b_st from rfl,
          B'_def, B'_def, neg_mul_neg, smul_mul_smul_comm, pow_two, sum_b_mul_sum_b]
      rw [h1, h2, h3, h4, ← smul_neg, ← smul_sub, ← smul_add, ← smul_add]
      suffices hsum :
          -(∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k a < k c), b q u hΔ k) -
          (∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k a < k b_st ∧ k b_st < k c),
            b q u hΔ k) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k a < k c ∧ k b_st < k c),
            b q u hΔ k) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ k a < k c ∧ k a < k b_st),
            b q u hΔ k) = 0 by
        rw [hsum, smul_zero]
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hac_lt : k a < k c
      · by_cases hab_lt : k a < k b_st
        · by_cases hbc_lt : k b_st < k c
          · simp [hac_lt, hab_lt, hbc_lt]
          · simp [hac_lt, hab_lt, hbc_lt]
        · have hbc_lt : k b_st < k c := lt_of_le_of_lt (not_lt.mp hab_lt) hac_lt
          simp [hac_lt, hab_lt, hbc_lt]
      · have hnot : ¬(k a < k b_st ∧ k b_st < k c) := fun ⟨h₁, h₂⟩ ↦ hac_lt (lt_trans h₁ h₂)
        simp [hac_lt, hnot]
    have hC : (B12 - B13) * B23 = ((q : R) - ↑q⁻¹) • B13 + B12 * B13 := by
      have hadd := congrArg (· + (B12 - B13) * B23) hA.symm
      rw [zero_add] at hadd
      calc
        (B12 - B13) * B23 =
            ((q : R) - ↑q⁻¹) • B13 - B12 * B23 + B13 * B23 + B13 * B12 + (B12 - B13) * B23 := hadd
        _ = ((q : R) - ↑q⁻¹) • B13 + B12 * B13 := by
            rw [sub_mul, ← hcomm_12_13]; abel
    -- Equation (`\label{eq:Tgg}`, `main.tex:1148-1170`)
    have hRHS : T q u hΔ j * (g q u hΔ i * g q u hΔ j) =
        T q u hΔ j * T q u hΔ i * T q u hΔ j + B12 * T q u hΔ j * T q u hΔ i +
          (((q : R) - ↑q⁻¹) • B13 - B12 * B23 + B13 * B23 + B13 * B12) * T q u hΔ j +
          ((B12 - B13) * B23) * T q u hΔ i + B13 := by
      have hterm2 : T q u hΔ j * B12 * T q u hΔ j =
          (((q : R) - ↑q⁻¹) • B13 + (B13 - B12) * B23) * T q u hΔ j + B13 := by
        calc
          T q u hΔ j * B12 * T q u hΔ j
            = (B13 * T q u hΔ j + (B13 - B12) * B23) * T q u hΔ j := by rw [hTj_B12]
          _ = B13 * (T q u hΔ j * T q u hΔ j) + (B13 - B12) * B23 * T q u hΔ j := by
              rw [add_mul, mul_assoc]
          _ = B13 * (((q : R) - ↑q⁻¹) • T q u hΔ j + 1) + (B13 - B12) * B23 * T q u hΔ j := by
              rw [T_mul_self]
          _ = _ := by
              rw [mul_add, mul_one, mul_smul_comm, ← smul_mul_assoc, add_mul]
              abel
      have hterm34 : T q u hΔ j * T q u hΔ i * B23 + T q u hΔ j * B12 * B23 =
          B12 * T q u hΔ j * T q u hΔ i + ((B12 - B13) * B23) * T q u hΔ i +
            (B13 * B12) * T q u hΔ j := by
        calc
          T q u hΔ j * T q u hΔ i * B23 + T q u hΔ j * B12 * B23
            = T q u hΔ j * (T q u hΔ i * B23) + T q u hΔ j * (B12 * B23) := by simp only [mul_assoc]
          _ = T q u hΔ j * (B13 * T q u hΔ i + (B13 - B23) * B12) + T q u hΔ j * (B12 * B23) := by
              rw [hTi_B23]
          _ = (T q u hΔ j * B13) * T q u hΔ i + T q u hΔ j * (B13 * B12) := by
              rw [mul_add, sub_mul, mul_sub, hcomm_12_23, mul_assoc (T q u hΔ j) B13]
              abel
          _ = (B12 * T q u hΔ j + (B12 - B13) * B23) * T q u hΔ i + (B13 * B12) * T q u hΔ j := by
              rw [hTj_B13, hTj_B13_B12]
          _ = _ := by rw [add_mul]
      calc
        T q u hΔ j * (g q u hΔ i * g q u hΔ j)
          = T q u hΔ j * ((T q u hΔ i + B12) * (T q u hΔ j + B23)) := by rw [hgi, hgj]
        _ = T q u hΔ j * T q u hΔ i * T q u hΔ j + T q u hΔ j * B12 * T q u hΔ j +
              (T q u hΔ j * T q u hΔ i * B23 + T q u hΔ j * B12 * B23) := by
            simp only [add_mul, mul_add, mul_assoc]
        _ = T q u hΔ j * T q u hΔ i * T q u hΔ j +
              ((((q : R) - ↑q⁻¹) • B13 + (B13 - B12) * B23) * T q u hΔ j + B13) +
              (B12 * T q u hΔ j * T q u hΔ i + ((B12 - B13) * B23) * T q u hΔ i +
                (B13 * B12) * T q u hΔ j) := by
            rw [hterm2, hterm34]
        _ = _ := by
            simp only [add_mul, sub_mul]
            abel
    rw [hLHS, hRHS, hA, zero_mul, add_zero, hC, T_braid (Or.inl hij)]
  have hstep1 : g q u hΔ i * g q u hΔ j * g q u hΔ i =
      g q u hΔ i * g q u hΔ j * T q u hΔ i + g q u hΔ i * (g q u hΔ j * B12) := by
    calc
      g q u hΔ i * g q u hΔ j * g q u hΔ i
        = (g q u hΔ i * g q u hΔ j) * (T q u hΔ i + B12) :=
          congrArg (g q u hΔ i * g q u hΔ j * ·) hgi
      _ = g q u hΔ i * g q u hΔ j * T q u hΔ i + g q u hΔ i * (g q u hΔ j * B12) := by
          rw [mul_add, mul_assoc (g q u hΔ i) (g q u hΔ j) B12]
  calc
    g q u hΔ i * g q u hΔ j * g q u hΔ i
      = g q u hΔ i * g q u hΔ j * T q u hΔ i + g q u hΔ i * (g q u hΔ j * B12) := hstep1
    _ = g q u hΔ i * g q u hΔ j * T q u hΔ i + (g q u hΔ i * B13) * g q u hΔ j := by
        rw [g_mul_B', hsj_a, hsj_b, ← mul_assoc]
    _ = T q u hΔ j * (g q u hΔ i * g q u hΔ j) + B23 * (g q u hΔ i * g q u hΔ j) := by
        rw [hkey, g_mul_B', hsi_a, hsi_c, mul_assoc]
    _ = (T q u hΔ j + B23) * (g q u hΔ i * g q u hΔ j) := (add_mul _ _ _).symm
    _ = g q u hΔ j * g q u hΔ i * g q u hΔ j := by rw [← hgj, mul_assoc]

/-- Symmetric braid relation for $|i - j| = 1$. -/
theorem g_braid_symm {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    g q u hΔ i * g q u hΔ j * g q u hΔ i = g q u hΔ j * g q u hΔ i * g q u hΔ j := by
  rcases h with hij | hji
  · exact g_braid hij
  · exact (g_braid hji).symm

end YokonumaElements

section MatsumotoAndBasis

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

private theorem g_braidWord_eq (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map (g q u hΔ)).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map (g q u hΔ)).prod := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · have hM : CoxeterMatrix.A (n - 1) i j = 3 := by
        rw [CoxeterMatrix.A]
        rcases hadj with h | h <;> simp [hij, h]
      have hM' : CoxeterMatrix.A (n - 1) j i = 3 := by
        rw [CoxeterMatrix.A]
        rcases hadj with h | h <;> simp [Ne.symm hij, h]
      simp only [CoxeterSystem.braidWord, hM, hM', TauCeti.prod_map_alternatingWord_three]
      exact (g_braid_symm hadj).symm
    · have hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
        have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
        omega
      have hM : CoxeterMatrix.A (n - 1) i j = 2 := by
        rw [CoxeterMatrix.A]
        have h1 : (i : ℕ) + 1 ≠ j := fun h ↦ hadj (Or.inl h)
        have h2 : (j : ℕ) + 1 ≠ i := fun h ↦ hadj (Or.inr h)
        simp [hij, h1, h2]
      have hM' : CoxeterMatrix.A (n - 1) j i = 2 := by
        rw [CoxeterMatrix.A]
        have h1 : (i : ℕ) + 1 ≠ j := fun h ↦ hadj (Or.inl h)
        have h2 : (j : ℕ) + 1 ≠ i := fun h ↦ hadj (Or.inr h)
        simp [Ne.symm hij, h1, h2]
      simp only [CoxeterSystem.braidWord, hM, hM', TauCeti.prod_map_alternatingWord_two]
      exact g_comm hdist

/-- Reduced-word Matsumoto element $g_w = g_{i_1} \cdots g_{i_\ell} \in \mathcal{H}_{n,r}$
for $w \in \mathfrak{S}(n)$ (`main.tex:1194-1198`). -/
noncomputable def gw (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ} :
    Equiv.Perm (Fin n) → ModifiedArikiKoikeAlgebra R q u hΔ n :=
  (TauCeti.existsUnique_reducedWordLift (permCoxeterSystem n) (g q u hΔ)
    (g_braidWord_eq (q := q) (u := u) (hΔ := hΔ))).choose

theorem gw_wordProd {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    gw q u hΔ ((permCoxeterSystem n).wordProd ω) = (ω.map (g q u hΔ)).prod :=
  (TauCeti.existsUnique_reducedWordLift (permCoxeterSystem n) (g q u hΔ)
    (g_braidWord_eq (q := q) (u := u) (hΔ := hΔ))).choose_spec.1 ω hω

@[simp]
theorem gw_one : gw q u hΔ (1 : Equiv.Perm (Fin n)) = 1 := by
  have hred : (permCoxeterSystem n).IsReduced ([] : List (Fin (n - 1))) := by
    simp [CoxeterSystem.IsReduced]
  have h := gw_wordProd (q := q) (u := u) (hΔ := hΔ) (n := n) hred
  simpa using h

@[simp]
theorem gw_transposition (i : Fin (n - 1)) :
    gw q u hΔ (transposition i) = g q u hΔ i := by
  have hred : (permCoxeterSystem n).IsReduced ([i] : List (Fin (n - 1))) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_singleton,
      (permCoxeterSystem n).length_simple, List.length_singleton]
  have h := gw_wordProd (q := q) (u := u) (hΔ := hΔ) (n := n) hred
  simpa [permCoxeterSystem_simple] using h

theorem gw_mul_of_length_add {v w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (v * w) =
      (permCoxeterSystem n).length v + (permCoxeterSystem n).length w) :
    gw q u hΔ (v * w) = gw q u hΔ v * gw q u hΔ w := by
  obtain ⟨ω₁, hω₁_red, hv⟩ := (permCoxeterSystem n).exists_isReduced v
  obtain ⟨ω₂, hω₂_red, hw⟩ := (permCoxeterSystem n).exists_isReduced w
  have hred : (permCoxeterSystem n).IsReduced (ω₁ ++ ω₂) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, ← hv, ← hw,
      List.length_append, h, hv, hw, hω₁_red.eq, hω₂_red.eq]
  have hprod : (permCoxeterSystem n).wordProd (ω₁ ++ ω₂) = v * w := by
    rw [CoxeterSystem.wordProd_append, ← hv, ← hw]
  rw [← hprod, gw_wordProd hred, List.map_append, List.prod_append,
    ← gw_wordProd hω₁_red, ← gw_wordProd hω₂_red, ← hv, ← hw]

/-- Invertibility of $g_w$ for every $w \in \mathfrak{S}(n)$. -/
theorem isUnit_gw (w : Equiv.Perm (Fin n)) : IsUnit (gw q u hΔ w) := by
  obtain ⟨ω, hω_red, hw⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [hw, gw_wordProd hω_red]
  clear w hw hω_red
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons]
    exact (isUnit_g i).mul ih

/-- Action of $g_w$ on $R[t_1, \ldots, t_n]$: $g_w a = (w \cdot a) g_w$. -/
theorem gw_mul_poly (w : Equiv.Perm (Fin n)) (a : ↥(polySubalgebra q u hΔ n)) :
    gw q u hΔ w * (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      ((symNPolyAction q u hΔ n w a : ↥(polySubalgebra q u hΔ n)) :
        ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ w := by
  obtain ⟨ω, hω_red, hw⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [hw]
  suffices h : ∀ (ω : List (Fin (n - 1))), (permCoxeterSystem n).IsReduced ω →
      ∀ (a : ↥(polySubalgebra q u hΔ n)),
        gw q u hΔ ((permCoxeterSystem n).wordProd ω) * (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
          ((symNPolyAction q u hΔ n ((permCoxeterSystem n).wordProd ω) a :
              ↥(polySubalgebra q u hΔ n)) : ModifiedArikiKoikeAlgebra R q u hΔ n) *
            gw q u hΔ ((permCoxeterSystem n).wordProd ω) from h ω hω_red a
  intro ω
  induction ω with
  | nil =>
    intro _ a
    simp
  | cons i ω ih =>
    intro hω a
    have hω_sub : (permCoxeterSystem n).IsReduced ω := hω.drop 1
    have hgw_cons : gw q u hΔ ((permCoxeterSystem n).wordProd (i :: ω)) =
        g q u hΔ i * gw q u hΔ ((permCoxeterSystem n).wordProd ω) := by
      rw [gw_wordProd hω, gw_wordProd hω_sub, List.map_cons, List.prod_cons]
    rw [hgw_cons, mul_assoc, ih hω_sub a, ← mul_assoc, g_mul_poly, mul_assoc]
    congr 1
    rw [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, map_mul, AlgEquiv.mul_apply]

/-- Action of $g_w$ on $t_i$: $g_w t_i = t_{w(i)} g_w$. -/
theorem gw_mul_t (w : Equiv.Perm (Fin n)) (i : Fin n) :
    gw q u hΔ w * t q u hΔ i = t q u hΔ (w i) * gw q u hΔ w := by
  simpa only [symNPolyAction_t] using gw_mul_poly w ⟨t q u hΔ i, t_mem_polySubalgebra i⟩

/-- Action of $g_w$ on $b_k$: $g_w b_k = b_{w \cdot k} g_w$. -/
theorem gw_mul_b (w : Equiv.Perm (Fin n)) (k : Fin n → Fin r) :
    gw q u hΔ w * b q u hΔ k = b q u hΔ (placePerm w k) * gw q u hΔ w := by
  simpa only [coe_bSub, symNPolyAction_bSub] using gw_mul_poly w (bSub q u hΔ k)

/-- Right multiplication when $\ell(w s_i) > \ell(w)$: $g_w g_i = g_{w s_i}$. -/
theorem gw_mul_g_of_not_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsRightDescent w i) :
    gw q u hΔ w * g q u hΔ i = gw q u hΔ (w * transposition i) := by
  have hlen : (permCoxeterSystem n).length (w * transposition i) =
      (permCoxeterSystem n).length w + (permCoxeterSystem n).length (transposition i) := by
    rw [← permCoxeterSystem_simple, (permCoxeterSystem n).length_simple]
    exact (permCoxeterSystem n).not_isRightDescent_iff.mp h
  rw [gw_mul_of_length_add hlen, gw_transposition]

/-- Right multiplication when $\ell(w s_i) < \ell(w)$:
$g_w g_i = g_{w s_i} + (q - q^{-1}) g_w e_i$. -/
theorem gw_mul_g_of_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsRightDescent w i) :
    gw q u hΔ w * g q u hΔ i =
      gw q u hΔ (w * transposition i) + ((q : R) - ↑q⁻¹) • (gw q u hΔ w * e q u hΔ i) := by
  have hnot : ¬(permCoxeterSystem n).IsRightDescent (w * transposition i) i := by
    rw [← permCoxeterSystem_simple]
    exact (permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp h
  have hgw : gw q u hΔ w = gw q u hΔ (w * transposition i) * g q u hΔ i := by
    have h1 := gw_mul_g_of_not_isRightDescent (q := q) (u := u) (hΔ := hΔ) hnot
    have hsimp : w * transposition i * transposition i = w := by
      rw [mul_assoc, ← permCoxeterSystem_simple, CoxeterSystem.simple_mul_simple_self, mul_one]
    rw [hsimp] at h1
    exact h1.symm
  calc
    gw q u hΔ w * g q u hΔ i
      = gw q u hΔ (w * transposition i) * (g q u hΔ i * g q u hΔ i) := by rw [hgw, mul_assoc]
    _ = gw q u hΔ (w * transposition i) *
          (1 + ((q : R) - ↑q⁻¹) • (e q u hΔ i * g q u hΔ i)) := by rw [g_mul_self]
    _ = gw q u hΔ (w * transposition i) +
          ((q : R) - ↑q⁻¹) • (gw q u hΔ (w * transposition i) * g q u hΔ i * e q u hΔ i) := by
        rw [mul_add, mul_one, mul_smul_comm, ← g_mul_e, mul_assoc]
    _ = _ := by rw [← hgw]

/-- Left multiplication when $\ell(s_i w) > \ell(w)$: $g_i g_w = g_{s_i w}$. -/
theorem g_mul_gw_of_not_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsLeftDescent w i) :
    g q u hΔ i * gw q u hΔ w = gw q u hΔ (transposition i * w) := by
  have hlen : (permCoxeterSystem n).length (transposition i * w) =
      (permCoxeterSystem n).length (transposition i) + (permCoxeterSystem n).length w := by
    rw [← permCoxeterSystem_simple, (permCoxeterSystem n).length_simple, add_comm]
    exact (permCoxeterSystem n).not_isLeftDescent_iff.mp h
  rw [gw_mul_of_length_add hlen, gw_transposition]

/-- Left multiplication when $\ell(s_i w) < \ell(w)$:
$g_i g_w = g_{s_i w} + (q - q^{-1}) e_i g_w$. -/
theorem g_mul_gw_of_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsLeftDescent w i) :
    g q u hΔ i * gw q u hΔ w =
      gw q u hΔ (transposition i * w) + ((q : R) - ↑q⁻¹) • (e q u hΔ i * gw q u hΔ w) := by
  have hnot : ¬(permCoxeterSystem n).IsLeftDescent (transposition i * w) i := by
    rw [← permCoxeterSystem_simple]
    exact (permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul.mp h
  have hgw : gw q u hΔ w = g q u hΔ i * gw q u hΔ (transposition i * w) := by
    have h1 := g_mul_gw_of_not_isLeftDescent (q := q) (u := u) (hΔ := hΔ) hnot
    have hsimp : transposition i * (transposition i * w) = w := by
      rw [← mul_assoc, ← permCoxeterSystem_simple, CoxeterSystem.simple_mul_simple_self, one_mul]
    rw [hsimp] at h1
    exact h1.symm
  calc
    g q u hΔ i * gw q u hΔ w
      = (g q u hΔ i * g q u hΔ i) * gw q u hΔ (transposition i * w) := by rw [hgw, mul_assoc]
    _ = (1 + ((q : R) - ↑q⁻¹) • (e q u hΔ i * g q u hΔ i)) *
          gw q u hΔ (transposition i * w) := by rw [g_mul_self]
    _ = gw q u hΔ (transposition i * w) +
          ((q : R) - ↑q⁻¹) • (e q u hΔ i * (g q u hΔ i * gw q u hΔ (transposition i * w))) := by
        rw [add_mul, one_mul, smul_mul_assoc, mul_assoc]
    _ = _ := by rw [← hgw]

/-- Bruhat-strict-lower $R[t_1, \ldots, t_n]$-span
$\sum_{w' < w} R[t_1, \ldots, t_n] T_{w'}$. -/
def bruhatLowerSubmodule (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (w : Equiv.Perm (Fin n)) : Submodule R (ModifiedArikiKoikeAlgebra R q u hΔ n) :=
  Submodule.span R
    {x | ∃ (w' : Equiv.Perm (Fin n)) (a : ↥(polySubalgebra q u hΔ n)),
      (permCoxeterSystem n).BruhatLE w' w ∧ w' ≠ w ∧
        x = (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * Tw q u hΔ w'}

private theorem mul_Tw_mem_bruhatLowerSubmodule {w w' : Equiv.Perm (Fin n)}
    (hle : (permCoxeterSystem n).BruhatLE w' w) (hne : w' ≠ w)
    (a : ↥(polySubalgebra q u hΔ n)) :
    (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * Tw q u hΔ w' ∈
      bruhatLowerSubmodule q u hΔ w :=
  Submodule.subset_span ⟨w', a, hle, hne, rfl⟩

private theorem poly_mul_mem_bruhatLowerSubmodule {w : Equiv.Perm (Fin n)}
    (c : ↥(polySubalgebra q u hΔ n)) {x : ModifiedArikiKoikeAlgebra R q u hΔ n}
    (hx : x ∈ bruhatLowerSubmodule q u hΔ w) :
    (c : ModifiedArikiKoikeAlgebra R q u hΔ n) * x ∈ bruhatLowerSubmodule q u hΔ w := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w', a, hle, hne, rfl⟩
    rw [← mul_assoc]
    exact mul_Tw_mem_bruhatLowerSubmodule hle hne (c * a)
  · simp
  · intro y z _ _ hy hz
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  · intro s y _ hy
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ s hy

private theorem T_mul_poly_mem (i : Fin (n - 1)) (a : ↥(polySubalgebra q u hΔ n)) :
    ∃ (a₁ a₂ : ↥(polySubalgebra q u hΔ n)),
      T q u hΔ i * (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
        (a₁ : ModifiedArikiKoikeAlgebra R q u hΔ n) * T q u hΔ i +
          (a₂ : ModifiedArikiKoikeAlgebra R q u hΔ n) := by
  let a₁ := symNPolyAction q u hΔ n (transposition i) a
  let a₂ := (a₁ - a) * B'Sub q u hΔ (strand i) (strandSucc i)
  refine ⟨a₁, a₂, ?_⟩
  have h := g_mul_poly (q := q) (u := u) (hΔ := hΔ) i a
  rw [g_def, add_mul, mul_add] at h
  have hcomm : B' q u hΔ (strand i) (strandSucc i) * (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
      (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * B' q u hΔ (strand i) (strandSucc i) :=
    mul_comm_of_mem_polySubalgebra (B'_mem_polySubalgebra _ _) a.2
  rw [hcomm] at h
  change T q u hΔ i * (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
    (a₁ : ModifiedArikiKoikeAlgebra R q u hΔ n) * T q u hΔ i +
      ((a₁ : ModifiedArikiKoikeAlgebra R q u hΔ n) - (a : ModifiedArikiKoikeAlgebra R q u hΔ n)) *
        B' q u hΔ (strand i) (strandSucc i)
  rw [sub_mul]
  calc
    T q u hΔ i * (a : ModifiedArikiKoikeAlgebra R q u hΔ n)
      = (T q u hΔ i * a + a * B' q u hΔ (strand i) (strandSucc i)) -
          a * B' q u hΔ (strand i) (strandSucc i) := (add_sub_cancel_right _ _).symm
    _ = _ := by rw [h]; abel

/-- Triangularity of $g_w$ with respect to the Bruhat order: for every $w \in \mathfrak{S}(n)$,
$g_w - T_w \in \sum_{w' < w} R[t_1, \ldots, t_n] T_{w'}$. -/
theorem gw_sub_Tw_mem_bruhatLowerSubmodule (w : Equiv.Perm (Fin n)) :
    gw q u hΔ w - Tw q u hΔ w ∈ bruhatLowerSubmodule q u hΔ w := by
  suffices h : ∀ l : ℕ, ∀ w : Equiv.Perm (Fin n), (permCoxeterSystem n).length w = l →
      gw q u hΔ w - Tw q u hΔ w ∈ bruhatLowerSubmodule q u hΔ w from
    h ((permCoxeterSystem n).length w) w rfl
  intro l
  induction l with
  | zero =>
    intro w hlen
    have hw : w = 1 := (permCoxeterSystem n).length_eq_zero_iff.mp hlen
    subst hw
    simp
  | succ l ih =>
    intro w hlen
    have hw_ne : w ≠ 1 := fun h ↦ by simp [h] at hlen
    obtain ⟨i, hi⟩ := (permCoxeterSystem n).exists_leftDescent_of_ne_one hw_ne
    let v := transposition i * w
    have hv_simp : v = (permCoxeterSystem n).simple i * w := by
      simp [v, permCoxeterSystem_simple]
    have hnot : ¬(permCoxeterSystem n).IsLeftDescent v i := by
      rw [hv_simp]
      exact (permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul.mp hi
    have hv_len : (permCoxeterSystem n).length v = l := by
      have h1 : (permCoxeterSystem n).length ((permCoxeterSystem n).simple i * w) + 1 =
          (permCoxeterSystem n).length w := (permCoxeterSystem n).isLeftDescent_iff.mp hi
      rw [hv_simp]
      omega
    have hw_eq : transposition i * v = w := by
      simp only [v, ← mul_assoc, ← permCoxeterSystem_simple,
        CoxeterSystem.simple_mul_simple_self, one_mul]
    have hw_simp : (permCoxeterSystem n).simple i * v = w := by
      rw [permCoxeterSystem_simple, hw_eq]
    have hstep : (permCoxeterSystem n).BruhatLE v w ∧ v ≠ w := by
      refine ⟨?_, fun heq ↦ ?_⟩
      · have hlt : (permCoxeterSystem n).length v <
            (permCoxeterSystem n).length ((permCoxeterSystem n).simple i * v) := by
          rw [hw_simp, hv_len, hlen]
          exact Nat.lt_succ_self l
        have hbs := ((permCoxeterSystem n).bruhatStep_simple_mul i hlt).bruhatLE
        rwa [hw_simp] at hbs
      · have := congrArg (permCoxeterSystem n).length heq
        omega
    have hgv : gw q u hΔ v - Tw q u hΔ v ∈ bruhatLowerSubmodule q u hΔ v := ih v hv_len
    let A := gw q u hΔ v - Tw q u hΔ v
    have hA_mem : A ∈ bruhatLowerSubmodule q u hΔ v := hgv
    have hgw_w : gw q u hΔ w = g q u hΔ i * gw q u hΔ v := by
      rw [← hw_eq, g_mul_gw_of_not_isLeftDescent hnot]
    have hTw_w : Tw q u hΔ w = T q u hΔ i * Tw q u hΔ v := by
      rw [← hw_eq, T_mul_Tw_of_not_isLeftDescent hnot]
    have hdiff : gw q u hΔ w - Tw q u hΔ w =
        B' q u hΔ (strand i) (strandSucc i) * Tw q u hΔ v +
          B' q u hΔ (strand i) (strandSucc i) * A + T q u hΔ i * A := by
      rw [hgw_w, hTw_w, g_def, show gw q u hΔ v = Tw q u hΔ v + A by simp [A], add_mul, mul_add,
        mul_add]
      abel
    rw [hdiff]
    have hmono : bruhatLowerSubmodule q u hΔ v ≤ bruhatLowerSubmodule q u hΔ w := by
      rw [bruhatLowerSubmodule, Submodule.span_le]
      rintro _ ⟨w', a, hle', hne', rfl⟩
      refine mul_Tw_mem_bruhatLowerSubmodule (hle'.trans hstep.1) (fun heq ↦ ?_) a
      have hlen' := hle'.length_lt_of_ne hne'
      rw [heq] at hlen'
      omega
    have hterm1 : B' q u hΔ (strand i) (strandSucc i) * Tw q u hΔ v ∈
        bruhatLowerSubmodule q u hΔ w :=
      mul_Tw_mem_bruhatLowerSubmodule hstep.1 hstep.2 (B'Sub q u hΔ (strand i) (strandSucc i))
    have hterm2 : B' q u hΔ (strand i) (strandSucc i) * A ∈ bruhatLowerSubmodule q u hΔ w :=
      poly_mul_mem_bruhatLowerSubmodule (B'Sub q u hΔ (strand i) (strandSucc i)) (hmono hA_mem)
    have hterm3 : T q u hΔ i * A ∈ bruhatLowerSubmodule q u hΔ w := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hA_mem
      · rintro _ ⟨w', a, hle', hne', rfl⟩
        obtain ⟨a₁, a₂, hTa⟩ := T_mul_poly_mem i a
        rw [← mul_assoc, hTa, add_mul, mul_assoc]
        have hw'_lt_w : (permCoxeterSystem n).BruhatLE w' w ∧ w' ≠ w := by
          refine ⟨hle'.trans hstep.1, fun heq ↦ ?_⟩
          have := hle'.length_lt_of_ne hne'
          rw [heq] at this
          omega
        have hpart2 : (a₂ : ModifiedArikiKoikeAlgebra R q u hΔ n) * Tw q u hΔ w' ∈
            bruhatLowerSubmodule q u hΔ w :=
          mul_Tw_mem_bruhatLowerSubmodule hw'_lt_w.1 hw'_lt_w.2 a₂
        have hs_w'_lt_w : (permCoxeterSystem n).BruhatLE (transposition i * w') w ∧
            transposition i * w' ≠ w := by
          have hle_s : (permCoxeterSystem n).BruhatLE ((permCoxeterSystem n).simple i * w')
              ((permCoxeterSystem n).simple i * v) :=
            hle'.simple_mul_of_not_isLeftDescent i hnot
          have hne_s : (permCoxeterSystem n).simple i * w' ≠
              (permCoxeterSystem n).simple i * v := fun h ↦ hne' (mul_left_cancel h)
          rw [hw_simp, permCoxeterSystem_simple] at hle_s hne_s
          exact ⟨hle_s, hne_s⟩
        refine Submodule.add_mem _ ?_ hpart2
        by_cases hdesc : (permCoxeterSystem n).IsLeftDescent w' i
        · rw [T_mul_Tw_of_isLeftDescent hdesc, mul_add, mul_smul_comm]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _
              (mul_Tw_mem_bruhatLowerSubmodule hw'_lt_w.1 hw'_lt_w.2 a₁))
            (mul_Tw_mem_bruhatLowerSubmodule hs_w'_lt_w.1 hs_w'_lt_w.2 a₁)
        · rw [T_mul_Tw_of_not_isLeftDescent hdesc]
          exact mul_Tw_mem_bruhatLowerSubmodule hs_w'_lt_w.1 hs_w'_lt_w.2 a₁
      · simp
      · intro y z _ _ hy hz
        rw [mul_add]
        exact Submodule.add_mem _ hy hz
      · intro s y _ hy
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ s hy
    exact Submodule.add_mem _ (Submodule.add_mem _ hterm1 hterm2) hterm3

/-- Monomial-$g_w$ basis element $t_1^{c_1} \cdots t_n^{c_n} g_w$. -/
noncomputable def gMonomialVec (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (x : RepIndex r n) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  tMonomial q u hΔ x.1 * gw q u hΔ x.2

theorem gMonomialVec_def (x : RepIndex r n) :
    gMonomialVec q u hΔ x = tMonomial q u hΔ x.1 * gw q u hΔ x.2 := by
  rfl

/-- Idempotent-$g_w$ basis element $b_k g_w$. -/
noncomputable def gIdempotentVec (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (x : RepIndex r n) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  b q u hΔ x.1 * gw q u hΔ x.2

theorem gIdempotentVec_def (x : RepIndex r n) :
    gIdempotentVec q u hΔ x = b q u hΔ x.1 * gw q u hΔ x.2 := by
  rfl

/-- Helper: every element of `bruhatLowerSubmodule w` has zero `shojiBasis` coefficient at every
$(c, v)$ with $\ell(v) \ge \ell(w)$. -/
private theorem shojiBasis_repr_eq_zero_of_mem_bruhatLower {w : Equiv.Perm (Fin n)}
    {x : ModifiedArikiKoikeAlgebra R q u hΔ n} (hx : x ∈ bruhatLowerSubmodule q u hΔ w)
    {c : Fin n → Fin r} {v : Equiv.Perm (Fin n)}
    (hv : (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length v) :
    (shojiBasis q u hΔ n).repr x (c, v) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w', a, hle, hne, rfl⟩
    have ha_sum : (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
        ∑ d : Fin n → Fin r, (polyMonomialBasis q u hΔ n).repr a d • tMonomial q u hΔ d := by
      have h := congrArg (polySubalgebra q u hΔ n).val
        ((polyMonomialBasis q u hΔ n).sum_repr a).symm
      rw [map_sum] at h
      refine h.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
      rw [map_smul]
      exact congrArg (_ • ·) (coe_polyMonomialBasis_apply d)
    have hlt : (permCoxeterSystem n).length w' < (permCoxeterSystem n).length w :=
      hle.length_lt_of_ne hne
    have hw'_ne : w' ≠ v := fun heq ↦ by rw [heq] at hlt; omega
    rw [ha_sum, Finset.sum_mul]
    change Finsupp.applyAddHom (c, v) ((shojiBasis q u hΔ n).repr _) = 0
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [smul_mul_assoc, ← shojiBasis_apply (q := q) (u := u) (hΔ := hΔ) (d, w'), map_smul,
      Finsupp.applyAddHom_apply, Finsupp.smul_apply, Module.Basis.repr_self]
    simp [hw'_ne]
  · simp
  · intro y z _ _ hy hz
    rw [map_add, Finsupp.add_apply, hy, hz, add_zero]
  · intro s y _ hy
    rw [map_smul, Finsupp.smul_apply, hy, smul_zero]

/-- Monomial-$g_w$ $R$-basis
$\{t_1^{c_1} \cdots t_n^{c_n} g_w \mid w \in \mathfrak{S}(n),\ 0 \le c_i \le r - 1\}$
of $\mathcal{H}_{n,r}$. -/
noncomputable def gMonomialBasis (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (n : ℕ) : Module.Basis (RepIndex r n) R (ModifiedArikiKoikeAlgebra R q u hΔ n) := by
  let cs := permCoxeterSystem n
  refine Module.Basis.mk (v := gMonomialVec q u hΔ) ?_ ?_
  · rw [linearIndependent_iff']
    intro s coeff hc
    let N : ℕ := s.sup (fun x : RepIndex r n ↦ cs.length x.2)
    have hbound : ∀ x ∈ s, cs.length x.2 ≤ N := fun x hx ↦
      Finset.le_sup (f := fun x : RepIndex r n ↦ cs.length x.2) hx
    suffices hdesc : ∀ d : ℕ, ∀ x ∈ s, N - cs.length x.2 = d → coeff x = 0 from
      fun x hx ↦ hdesc (N - cs.length x.2) x hx rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x hx hd
      have hrepr0 :
          (shojiBasis q u hΔ n).repr (∑ y ∈ s, coeff y • gMonomialVec q u hΔ y) x = 0 := by
        rw [hc, map_zero, Finsupp.zero_apply]
      have hterm : ∀ y ∈ s,
          (shojiBasis q u hΔ n).repr (coeff y • gMonomialVec q u hΔ y) x =
            if y = x then coeff x else 0 := by
        intro y hy
        by_cases hgt : cs.length x.2 < cs.length y.2
        · have hyN : cs.length y.2 ≤ N := hbound y hy
          have hd' : N - cs.length y.2 < d := by omega
          have hcy : coeff y = 0 := ih (N - cs.length y.2) hd' y hy rfl
          have hne : y ≠ x := fun h ↦ by rw [h] at hgt; exact lt_irrefl _ hgt
          simp [hcy, hne]
        · have hle : cs.length y.2 ≤ cs.length x.2 := not_lt.mp hgt
          have hsplit : gMonomialVec q u hΔ y =
              shojiBasis q u hΔ n y +
                tMonomial q u hΔ y.1 * (gw q u hΔ y.2 - Tw q u hΔ y.2) := by
            rw [gMonomialVec_def, shojiBasis_apply, mul_sub]
            abel
          have hlow : tMonomial q u hΔ y.1 * (gw q u hΔ y.2 - Tw q u hΔ y.2) ∈
              bruhatLowerSubmodule q u hΔ y.2 :=
            poly_mul_mem_bruhatLowerSubmodule
              ⟨tMonomial q u hΔ y.1, tMonomial_mem_polySubalgebra y.1⟩
              (gw_sub_Tw_mem_bruhatLowerSubmodule y.2)
          have hzero := shojiBasis_repr_eq_zero_of_mem_bruhatLower (q := q) (u := u) (hΔ := hΔ)
            hlow (c := x.1) (v := x.2) hle
          rw [hsplit, smul_add, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
            map_smul, Finsupp.smul_apply, hzero, smul_zero, add_zero, Module.Basis.repr_self,
            Finsupp.single_apply, smul_eq_mul]
          by_cases hyx : y = x
          · subst hyx; simp
          · simp [hyx]
      have hsum : (shojiBasis q u hΔ n).repr (∑ y ∈ s, coeff y • gMonomialVec q u hΔ y) x =
          ∑ y ∈ s, (shojiBasis q u hΔ n).repr (coeff y • gMonomialVec q u hΔ y) x := by
        change Finsupp.applyAddHom x ((shojiBasis q u hΔ n).repr _) = _
        rw [map_sum, map_sum]
        rfl
      rw [hsum] at hrepr0
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s x] at hrepr0
      simp only [hx, ↓reduceIte] at hrepr0
      exact hrepr0
  · have hTw_mem : ∀ l : ℕ, ∀ (w : Equiv.Perm (Fin n)), cs.length w = l →
        ∀ (a : ↥(polySubalgebra q u hΔ n)),
          (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * Tw q u hΔ w ∈
            Submodule.span R (Set.range (gMonomialVec (R := R) q u hΔ (n := n))) := by
      intro l
      induction l using Nat.strong_induction_on with
      | ind l ih =>
        intro w hlen a
        have ha_gw : (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ w ∈
            Submodule.span R (Set.range (gMonomialVec (R := R) q u hΔ (n := n))) := by
          have ha_sum : (a : ModifiedArikiKoikeAlgebra R q u hΔ n) =
              ∑ c : Fin n → Fin r,
                (polyMonomialBasis q u hΔ n).repr a c • tMonomial q u hΔ c := by
            have h := congrArg (polySubalgebra q u hΔ n).val
              ((polyMonomialBasis q u hΔ n).sum_repr a).symm
            rw [map_sum] at h
            refine h.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
            rw [map_smul]
            exact congrArg (_ • ·) (coe_polyMonomialBasis_apply c)
          rw [ha_sum, Finset.sum_mul]
          refine Submodule.sum_mem _ fun c _ ↦ ?_
          rw [smul_mul_assoc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, w), rfl⟩)
        have hlow : (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * (gw q u hΔ w - Tw q u hΔ w) ∈
            Submodule.span R (Set.range (gMonomialVec (R := R) q u hΔ (n := n))) := by
          have hmem := poly_mul_mem_bruhatLowerSubmodule a (gw_sub_Tw_mem_bruhatLowerSubmodule w)
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨w', a', hle, hne, rfl⟩
            have hlt : cs.length w' < l := hlen ▸ hle.length_lt_of_ne hne
            exact ih (cs.length w') hlt w' rfl a'
          · exact Submodule.zero_mem _
          · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
          · intro s x _ hx; exact Submodule.smul_mem _ s hx
        have heq : (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * Tw q u hΔ w =
            (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * gw q u hΔ w -
              (a : ModifiedArikiKoikeAlgebra R q u hΔ n) * (gw q u hΔ w - Tw q u hΔ w) := by
          rw [mul_sub]; abel
        rw [heq]
        exact Submodule.sub_mem _ ha_gw hlow
    rintro x -
    rw [← (shojiBasis q u hΔ n).sum_repr x]
    refine Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ ?_
    rw [shojiBasis_apply]
    exact hTw_mem (cs.length y.2) y.2 rfl
      ⟨tMonomial q u hΔ y.1, tMonomial_mem_polySubalgebra y.1⟩

@[simp]
theorem gMonomialBasis_apply (x : RepIndex r n) :
    gMonomialBasis q u hΔ n x = tMonomial q u hΔ x.1 * gw q u hΔ x.2 := by
  rw [gMonomialBasis, Module.Basis.mk_apply, gMonomialVec_def]

/-- Idempotent-$g_w$ $R$-basis $\{b_k g_w \mid k \in [1, r]^n,\ w \in \mathfrak{S}(n)\}$ of
$\mathcal{H}_{n,r}$. -/
noncomputable def gIdempotentBasis (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (n : ℕ) : Module.Basis (RepIndex r n) R (ModifiedArikiKoikeAlgebra R q u hΔ n) := by
  let bMon := polyMonomialBasis q u hΔ n
  let bId := idempotentBasis q u hΔ n
  refine Module.Basis.mk (v := gIdempotentVec q u hΔ) ?_ ?_
  · rw [linearIndependent_iff']
    intro s coeff hc x hx
    have hcoeff : ∀ c : Fin n → Fin r,
        ∑ k : Fin n → Fin r,
          (if (k, x.2) ∈ s then coeff (k, x.2) else 0) * bMon.repr (bSub q u hΔ k) c = 0 := by
      intro c
      have hrepr : (gMonomialBasis q u hΔ n).repr
          (∑ y ∈ s, coeff y • gIdempotentVec q u hΔ y) (c, x.2) = 0 := by
        rw [hc, map_zero, Finsupp.zero_apply]
      have hexp : ∀ y ∈ s,
          (gMonomialBasis q u hΔ n).repr (coeff y • gIdempotentVec q u hΔ y) (c, x.2) =
            if y.2 = x.2 then coeff y * bMon.repr (bSub q u hΔ y.1) c else 0 := by
        intro y _
        have hby : b q u hΔ y.1 =
            ∑ d : Fin n → Fin r, bMon.repr (bSub q u hΔ y.1) d • tMonomial q u hΔ d := by
          have h := congrArg (polySubalgebra q u hΔ n).val (bMon.sum_repr (bSub q u hΔ y.1)).symm
          rw [map_sum] at h
          refine (coe_bSub y.1).symm.trans (h.trans (Finset.sum_congr rfl fun d _ ↦ ?_))
          rw [map_smul]
          exact congrArg (_ • ·) (coe_polyMonomialBasis_apply d)
        rw [gIdempotentVec_def, hby, Finset.sum_mul, Finset.smul_sum]
        change Finsupp.applyAddHom (c, x.2) ((gMonomialBasis q u hΔ n).repr _) = _
        rw [map_sum, map_sum]
        have hinner : ∀ d : Fin n → Fin r,
            (gMonomialBasis q u hΔ n).repr
              (coeff y • (bMon.repr (bSub q u hΔ y.1) d • tMonomial q u hΔ d * gw q u hΔ y.2))
              (c, x.2) =
              if d = c ∧ y.2 = x.2 then coeff y * bMon.repr (bSub q u hΔ y.1) c else 0 := by
          intro d
          rw [smul_mul_assoc, smul_smul, ← gMonomialBasis_apply (q := q) (u := u) (hΔ := hΔ)
            (d, y.2), map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
            smul_eq_mul]
          by_cases hdc : d = c
          · subst hdc
            by_cases hwy : y.2 = x.2
            · simp [hwy]
            · simp [hwy]
          · simp [hdc]
        simp_rw [Finsupp.applyAddHom_apply, hinner]
        by_cases hwy : y.2 = x.2
        · simp [hwy]
        · simp [hwy]
      have hsum : (gMonomialBasis q u hΔ n).repr
          (∑ y ∈ s, coeff y • gIdempotentVec q u hΔ y) (c, x.2) =
          ∑ y ∈ s, (gMonomialBasis q u hΔ n).repr (coeff y • gIdempotentVec q u hΔ y) (c, x.2) := by
        change Finsupp.applyAddHom (c, x.2) ((gMonomialBasis q u hΔ n).repr _) = _
        rw [map_sum, map_sum]
        rfl
      rw [hsum, Finset.sum_congr rfl hexp] at hrepr
      have hslice : ∑ k : Fin n → Fin r,
          (if (k, x.2) ∈ s then coeff (k, x.2) else 0) * bMon.repr (bSub q u hΔ k) c =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin r ↦ (k, x.2) ∈ s),
            coeff (k, x.2) * bMon.repr (bSub q u hΔ k) c := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp
      refine (hslice.trans ?_).trans hrepr
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ ↦ (k, x.2)) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, rfl⟩
      · intro k₁ _ k₂ _ heq
        exact (Prod.ext_iff.mp heq).1
      · intro y hy
        have hys := (Finset.mem_filter.mp hy).1
        have hy2 := (Finset.mem_filter.mp hy).2
        refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl hy2.symm⟩
        cases y
        dsimp only at hy2 ⊢
        subst hy2
        exact hys
      · intro k _
        rfl
    have hlin0 : ∑ k : Fin n → Fin r,
        (if (k, x.2) ∈ s then coeff (k, x.2) else 0) • bSub q u hΔ k = 0 := by
      apply bMon.repr.injective
      ext c
      rw [map_zero, Finsupp.zero_apply]
      change Finsupp.applyAddHom c (bMon.repr _) = 0
      rw [map_sum, map_sum]
      simpa only [Finsupp.applyAddHom_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul] using hcoeff c
    have hli := linearIndependent_iff'.mp bId.linearIndependent Finset.univ
      (fun k ↦ if (k, x.2) ∈ s then coeff (k, x.2) else 0)
      (by simpa [bId, coe_idempotentBasis_apply] using hlin0) x.1 (Finset.mem_univ x.1)
    simpa [hx] using hli
  · rintro z -
    rw [← (gMonomialBasis q u hΔ n).sum_repr z]
    refine Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ ?_
    rw [gMonomialBasis_apply]
    have ht_sum : tMonomial q u hΔ y.1 =
        ∑ k : Fin n → Fin r,
          bId.repr ⟨tMonomial q u hΔ y.1, tMonomial_mem_polySubalgebra y.1⟩ k • b q u hΔ k := by
      have h := congrArg (polySubalgebra q u hΔ n).val
        (bId.sum_repr ⟨tMonomial q u hΔ y.1, tMonomial_mem_polySubalgebra y.1⟩).symm
      rw [map_sum] at h
      refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [map_smul]
      refine congrArg (_ • ·) ?_
      change ((bId k : ↥(polySubalgebra q u hΔ n)) : ModifiedArikiKoikeAlgebra R q u hΔ n) = _
      rw [coe_idempotentBasis_apply, coe_bSub]
    rw [ht_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, y.2), rfl⟩)

@[simp]
theorem gIdempotentBasis_apply (x : RepIndex r n) :
    gIdempotentBasis q u hΔ n x = b q u hΔ x.1 * gw q u hΔ x.2 := by
  rw [gIdempotentBasis, Module.Basis.mk_apply, gIdempotentVec_def]

end MatsumotoAndBasis

end Papers.arxiv_2308_10387
