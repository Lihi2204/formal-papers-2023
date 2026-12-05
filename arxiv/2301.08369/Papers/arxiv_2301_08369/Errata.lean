module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.CliquesAndMultipartite
public import Papers.arxiv_2301_08369.CyclesAndChains
public import Papers.arxiv_2301_08369.PreservingTransforms
public import Papers.arxiv_2301_08369.LambdaSubgraphs
public import Papers.arxiv_2301_08369.LandscapeConnections

/-!
# Disproofs and Sharp Repairs for Errata in `arXiv:2301.08369v1`

Formalizes compiling counterexamples on genuine connected and domain graphs together with sharp
repairs for every mathematical and catalog discrepancy found in
`ck.tex` (`arXiv:2301.08369v1`), under standard Lean axioms.

## Main declarations

- **Section 3**: `star_printed_topVec_fails_and_repaired`,
  `completeMultipartite_top_rootMultiplicity`, `cycle_printed_index_and_max_zeros`,
  `chain_printed_odd_divisors_counterexample`.
- **Section 4**: `regularExpand_zero_root_and_disconnected_counterexample`,
  `softSquare_unscaled_weight_fails_and_repaired`.
- **Sections 6.2 & 6.3**: `case_iv_connected_counterexample`,
  `case_iv_printed_projection_eqs_false`, `sec62_and_sec63_errata_summary`.
- **Sections 6.5–6.11 & Appendices A–B**: `sec65_to_sec611_errata_summary`,
  `tab7aa_graph5_30_and_5_21_errata`, `appendixA_and_B_errata_summary`,
  `appendixB_links_column_repairs`.
-/

public section

open scoped Matrix BigOperators SimpleGraph

namespace Papers.arxiv_2301_08369

private lemma lapMatrix_mulVec_apply_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    (G.lapMatrix ℝ *ᵥ x) v = ∑ u : V, if G.Adj v u then x v - x u else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_filter]
  exact Finset.sum_congr (by ext u; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

private lemma isLapEigenvector_iff_forall {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} {x : V → ℝ} :
    IsLapEigenvector G lam x ↔
      x ≠ 0 ∧ ∀ v : V, (∑ u : V, if G.Adj v u then x v - x u else 0) = lam * x v := by
  classical
  rw [isLapEigenvector_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h v ↦ by simpa [lapMatrix_mulVec_apply_ite, Pi.smul_apply] using congr_fun h v,
     fun h ↦ by ext v; simpa [lapMatrix_mulVec_apply_ite, Pi.smul_apply] using h v⟩

private lemma weightedLapMatrix_mulVec_apply_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a)
    (x : V → ℝ) (v : V) :
    (G.weightedLapMatrix w *ᵥ x) v = ∑ u : V, if G.Adj v u then w v u * (x v - x u) else 0 := by
  change (∑ u : V, G.weightedLapMatrix w v u * x u) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.weightedLapMatrix_apply_same]
  have hdiag : (∑ k : V, if G.Adj k v then w k v else 0) =
      ∑ u ∈ Finset.univ.erase v, if G.Adj v u then w v u else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      show (if G.Adj v v then w v v else 0) = 0 by simp, zero_add]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [G.adj_comm, hw]
  have hoff : (∑ u ∈ Finset.univ.erase v, G.weightedLapMatrix w v u * x u) =
      ∑ u ∈ Finset.univ.erase v, (if G.Adj v u then -w v u else 0) * x u :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne G w (Finset.ne_of_mem_erase hu).symm]
  rw [hdiag, hoff, Finset.sum_mul, ← Finset.sum_add_distrib, show (∑ u ∈ Finset.univ.erase v,
      ((if G.Adj v u then w v u else 0) * x v + (if G.Adj v u then -w v u else 0) * x u)) =
      ∑ u ∈ Finset.univ.erase v, if G.Adj v u then w v u * (x v - x u) else 0 from
      Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring,
    ← Finset.add_sum_erase _ (fun u ↦ if G.Adj v u then w v u * (x v - x u) else 0)
      (Finset.mem_univ v)]
  simp

private lemma isWeightedLapEigenvector_iff_forall {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ a b, w a b = w b a)
    {lam : ℝ} {x : V → ℝ} :
    IsWeightedLapEigenvector G w lam x ↔
      x ≠ 0 ∧ ∀ v : V, (∑ u : V, if G.Adj v u then w v u * (x v - x u) else 0) = lam * x v := by
  classical
  rw [isWeightedLapEigenvector_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h v ↦ by
        simpa [weightedLapMatrix_mulVec_apply_ite G hw, Pi.smul_apply] using congr_fun h v,
     fun h ↦ by ext v; simpa [weightedLapMatrix_mulVec_apply_ite G hw, Pi.smul_apply] using h v⟩

private lemma sum_elim_eq_self {α β γ : Type*} (f : α ⊕ β → γ) :
    Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
  ext x; cases x <;> rfl

/-! ### Section 3 Errata: Stars, Multipartite Graphs, Cycles, and Chains -/

section Section3Errata

/-- **Section 3.1 erratum (`ck.tex:337`)**: for every `2 ≤ n`, the printed vector
`(n + 1) e₀ - ∑ k ≠ 0, eₖ` has coordinate sum `2 ≠ 0` and fails to be a Laplacian eigenvector
of `starGraph ⟨0, _⟩` for `λ = n`, whereas `starTopVec n` (`(n - 1) e₀ - ∑ k ≠ 0, eₖ`) succeeds. -/
theorem star_printed_topVec_fails_and_repaired {n : ℕ} (hn : 2 ≤ n) :
    let v_bad : Fin n → ℝ := fun j ↦ if j = ⟨0, by omega⟩ then (n : ℝ) + 1 else -1
    ¬ IsLapEigenvector (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) (n : ℝ) v_bad ∧
      IsLapEigenvector (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) (n : ℝ) (starTopVec n) := by
  intro v_bad
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ j : Fin n, v_bad j = 2 := by
    let i₀ : Fin n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ v_bad (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, v_bad j = -((n : ℝ) - 1) := by
      calc ∑ j ∈ Finset.univ.erase i₀, v_bad j
          = ∑ _j ∈ Finset.univ.erase i₀, (-1 : ℝ) :=
              Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
                absurd h (Finset.mem_erase.mp hj).1
        _ = (n - 1 : ℕ) • (-1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
        _ = -((n : ℝ) - 1) := by rw [nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]; ring
    rw [hrest]; dsimp only [v_bad, i₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
  refine ⟨fun h ↦ by have h0 := h.sum_eq_zero hn0; linarith,
    isLapEigenvector_starTopVec hn⟩

/-- **Section 3.2 erratum (`ck.tex:373`)**: for `1 ≤ p` and nonempty part sizes `s : Fin p → ℕ`,
the top eigenvalue `N = ∑ i, s i` of `K_{s₀,...,s_{p-1}}` has multiplicity `p - 1` (not `p`). -/
theorem completeMultipartite_top_rootMultiplicity {p : ℕ} (hp : 1 ≤ p) (s : Fin p → ℕ)
    (hs : ∀ i : Fin p, 1 ≤ s i) :
    let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin p ↦ Fin (s i))
    let N : ℕ := ∑ i : Fin p, s i
    (G.lapMatrix ℝ).charpoly.rootMultiplicity (N : ℝ) = p - 1 ∧
      (G.lapMatrix ℝ).charpoly.rootMultiplicity (N : ℝ) ≠ p := by
  intro G N
  have hcp := charpoly_lapMatrix_completeMultipartiteGraph hp s hs
  have hp_pos : 0 < p := by omega
  have hN_pos : 0 < N := by
    have h0 := hs ⟨0, hp_pos⟩
    have hle : s ⟨0, hp_pos⟩ ≤ N :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hN_ne0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hsub_ne : ∀ i : Fin p, ((N - s i : ℕ) : ℝ) ≠ (N : ℝ) := fun i heq ↦ by
    have hsi_le : s i ≤ N := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hnat : N - s i = N := Nat.cast_injective heq
    have hsi := hs i
    omega
  have hX_ne : (Polynomial.X : Polynomial ℝ) ≠ 0 := Polynomial.X_ne_zero
  have hpow_ne : (Polynomial.X - Polynomial.C (N : ℝ)) ^ (p - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hprod_ne : (∏ i : Fin p, (Polynomial.X - Polynomial.C ((N - s i : ℕ) : ℝ)) ^
      (s i - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hrmX : (Polynomial.X : Polynomial ℝ).rootMultiplicity (N : ℝ) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [hN_ne0])
  have hrmProd :
      (∏ i : Fin p, (Polynomial.X - Polynomial.C ((N - s i : ℕ) : ℝ)) ^ (s i - 1)).rootMultiplicity
        (N : ℝ) = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      rw [Polynomial.eval_pow]
      exact pow_ne_zero _ (by simp [sub_eq_zero, (hsub_ne i).symm])
  have hrmPow : ((Polynomial.X - Polynomial.C (N : ℝ)) ^ (p - 1)).rootMultiplicity (N : ℝ) =
      p - 1 :=
    Polynomial.rootMultiplicity_X_sub_C_pow (N : ℝ) (p - 1)
  have hrm : (G.lapMatrix ℝ).charpoly.rootMultiplicity (N : ℝ) = p - 1 := by
    dsimp only [G]
    rw [hcp]
    change (Polynomial.X * (Polynomial.X - Polynomial.C (N : ℝ)) ^ (p - 1) *
      ∏ i : Fin p, (Polynomial.X - Polynomial.C ((N - s i : ℕ) : ℝ)) ^
        (s i - 1)).rootMultiplicity (N : ℝ) = p - 1
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hX_ne hpow_ne) hprod_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hX_ne hpow_ne),
      hrmX, hrmPow, hrmProd, zero_add, add_zero]
  exact ⟨hrm, by rw [hrm]; omega⟩

/-- **Section 3.3 errata (`ck.tex:404-405, 445`)**:
(1) for `n = 2p` (`p ≥ 2`), `μ_p` (`cycleEigenvalue (2 * p) (p - 1)`) is `< 4` (with `μ₁ = 2` on
`C₄`), whereas `4 = cycleEigenvalue (2 * p) p` (`μ_{p+1}`);
(2) `n / 2` soft zeros on `cycleGraph n` are NOT reached for all even `n` (`C₆` has no
eigenvector with `3` zeros), and are reached iff `4 ∣ n`. -/
theorem cycle_printed_index_and_max_zeros :
    (∀ p : ℕ, 2 ≤ p → cycleEigenvalue (2 * p) (p - 1) < 4 ∧ cycleEigenvalue (2 * p) p = 4) ∧
      cycleEigenvalue 4 1 = 2 ∧
      (¬ ∃ lam : ℝ, ∃ x : Fin 6 → ℝ, IsLapEigenvector (SimpleGraph.cycleGraph 6) lam x ∧
        (Finset.univ.filter fun j : Fin 6 ↦ x j = 0).card = 3) ∧
      (∀ n : ℕ, 3 ≤ n →
        ((∃ lam : ℝ, ∃ x : Fin n → ℝ, IsLapEigenvector (SimpleGraph.cycleGraph n) lam x ∧
          ((Finset.univ.filter fun j : Fin n ↦ x j = 0).card : ℝ) = (n : ℝ) / 2) ↔
          4 ∣ n)) :=
  ⟨fun p hp ↦ ⟨cycleEigenvalue_half_sub_one_lt_four hp, by
      simpa [show 2 * p / 2 = p by omega] using
        cycleEigenvalue_half (n := 2 * p) (by omega) ⟨p, by omega⟩⟩,
   cycleEigenvalue_four_one_eq_two,
   not_exists_lapEigenvector_cycleGraph_six_three_zeros,
   fun _ hn ↦ exists_lapEigenvector_card_filter_eq_zero_half_real_iff hn⟩

/-- **Section 3.4 erratum (`ck.tex:464-465`)**:
`2 * 0 + 1 = 1` divides every `n ≥ 1`, yet `chainVec n k 0 ≠ 0` for all `k`; and for `n = 9`,
`k = 2` (`1`-indexed `k = 3`, odd), `2 * 1 + 1 = 3 ∣ 9` yet `chainVec 9 2 1 ≠ 0`, repaired by
`isZero_chainVec_iff_dvd_gcd`. -/
theorem chain_printed_odd_divisors_counterexample :
    (∀ (n : ℕ) (hn : 1 ≤ n) (k : Fin n), chainVec n k ⟨0, by omega⟩ ≠ 0) ∧
      chainVec 9 ⟨2, by decide⟩ ⟨1, by decide⟩ ≠ 0 :=
  ⟨fun _ hn k ↦ chainVec_zero_vertex_ne_zero hn k, chainVec_nine_two_one_ne_zero⟩

end Section3Errata

/-! ### Section 4 Errata: Regular Expansion and Weighted Soft Square -/

section Section4Errata

/-- **Section 4.4 errata (`ck.tex:643-651, 678-679, 697-699`)**:
1. Connected `G = extendAtRoot 1 (cycleGraph 4)` with `x = articulateVec ![1, 0, -1, 0]`
   (`x none = 0`, `lam = 2`, `(G.degree none : ℝ) = 1 ≠ 2`) expands by `⊤ : SimpleGraph (Fin 2)`
   to a valid `2`-eigenvector of `regularExpandGraph G none (⊤ : SimpleGraph (Fin 2))`, refuting
   `λ = p`.
2. On the same `G` with disconnected `1`-regular `H = (⊤ : SimpleGraph (Fin 2)) ⊕g ⊤` and
   `y = Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)`, `y` is harmonic on `H` and `∑ w, y w = 0 = x none`,
   satisfying `\label{cond_contrac}` (`ck.tex:699`), yet `Sum.elim (fun v ↦ x v.1) y` fails
   `IsLapEigenvector (regularExpandGraph G none H) 2`. -/
theorem regularExpand_zero_root_and_disconnected_counterexample :
    let G := SimpleGraph.extendAtRoot (1 : Fin 4) (SimpleGraph.cycleGraph 4)
    let x := articulateVec ![1, 0, -1, 0]
    let H : SimpleGraph (Fin 2 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    let y : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    let _ := Classical.decRel G.Adj
    G.Connected ∧ IsLapEigenvector G 2 x ∧ x none = 0 ∧ (G.degree none : ℝ) ≠ 2 ∧
      IsLapEigenvector (regularExpandGraph G none (⊤ : SimpleGraph (Fin 2))) 2
        (regularExpandVec x none (Fin 2)) ∧
      H.IsRegularOfDegree 1 ∧
      (∀ w, (1 : ℝ) * y w = ∑ w' ∈ H.neighborFinset w, y w') ∧
      (∑ w, y w = x none) ∧
      ¬ IsLapEigenvector (regularExpandGraph G none H) 2 (Sum.elim (fun v ↦ x v.1) y) := by
  intro G x H y _
  have hC4 : IsLapEigenvector (SimpleGraph.cycleGraph 4) 2 ![1, 0, -1, 0] := by
    have hadj4 : ∀ a b : Fin 4, (SimpleGraph.cycleGraph 4).Adj a b ↔
        (a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
        (a = 2 ∧ (b = 1 ∨ b = 3)) ∨ (a = 3 ∧ (b = 2 ∨ b = 0)) := by decide
    rw [isLapEigenvector_iff_forall (SimpleGraph.cycleGraph 4)]
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, fun i ↦ ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_four, hadj4] <;> norm_num
  have hxG : IsLapEigenvector G 2 x :=
    isLapEigenvector_extendAtRoot (SimpleGraph.cycleGraph 4) (i := 1) hC4 (by simp)
  have hsoft : ∀ s : Option (Fin 4), G.Adj none s → x s = 0 := by
    rintro (_ | k) hadj
    · exact absurd hadj (G.loopless.irrefl _)
    · dsimp only [G] at hadj
      rw [SimpleGraph.extendAtRoot_adj_none_some] at hadj
      subst hadj
      simp [x]
  have hconnG : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hnone : ∀ w : Option (Fin 4), G.Reachable none w := by
      rintro (_ | k)
      · exact SimpleGraph.Reachable.refl _
      · have h1k : (SimpleGraph.cycleGraph 4).Reachable 1 k :=
          ((isCycle_iff (SimpleGraph.cycleGraph 4)).mp (isCycle_cycleGraph (by decide))).1 1 k
        have hstep : G.Adj none (some 1) := by
          dsimp only [G]; rw [SimpleGraph.extendAtRoot_adj_none_some]
        exact hstep.reachable.trans (h1k.map
          { toFun := some, map_rel' := fun {_ _} h ↦ by
              dsimp only [G]; rw [SimpleGraph.extendAtRoot_adj_some_some]; exact h })
    exact (hnone u).symm.trans (hnone v)
  have hdeg1 : G.degree none = 1 := by
    have hnf : G.neighborFinset none = {some 1} := by
      ext w; rcases w with _ | k <;> simp [G, SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  have hHreg : H.IsRegularOfDegree 1 := by
    rintro (a | a)
    · have hnf : H.neighborFinset (Sum.inl a) = {Sum.inl (1 - a)} := by
        ext (b | b)
        · simp only [H, SimpleGraph.mem_neighborFinset, SimpleGraph.sum_adj,
            Finset.mem_singleton, Sum.inl.injEq]
          fin_cases a <;> fin_cases b <;> decide
        · simp [H, SimpleGraph.mem_neighborFinset]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
    · have hnf : H.neighborFinset (Sum.inr a) = {Sum.inr (1 - a)} := by
        ext (b | b)
        · simp [H, SimpleGraph.mem_neighborFinset]
        · simp only [H, SimpleGraph.mem_neighborFinset, SimpleGraph.sum_adj,
            Finset.mem_singleton, Sum.inr.injEq]
          fin_cases a <;> fin_cases b <;> decide
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  have hK2reg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := fun a ↦ by
    have hnf : (⊤ : SimpleGraph (Fin 2)).neighborFinset a = {1 - a} := by
      ext b; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  have hharm : ∀ w, (1 : ℝ) * y w = ∑ w' ∈ H.neighborFinset w, y w' := by
    rintro (a | a)
    · have hnf : H.neighborFinset (Sum.inl a) = {Sum.inl (1 - a)} := by
        ext (b | b)
        · simp only [H, SimpleGraph.mem_neighborFinset, SimpleGraph.sum_adj,
            Finset.mem_singleton, Sum.inl.injEq]
          fin_cases a <;> fin_cases b <;> decide
        · simp [H, SimpleGraph.mem_neighborFinset]
      rw [hnf, Finset.sum_singleton]; simp [y]
    · have hnf : H.neighborFinset (Sum.inr a) = {Sum.inr (1 - a)} := by
        ext (b | b)
        · simp [H, SimpleGraph.mem_neighborFinset]
        · simp only [H, SimpleGraph.mem_neighborFinset, SimpleGraph.sum_adj,
            Finset.mem_singleton, Sum.inr.injEq]
          fin_cases a <;> fin_cases b <;> decide
      rw [hnf, Finset.sum_singleton]; simp [y]
  have hysum : ∑ w, y w = x none := by
    rw [Fintype.sum_sum_type]; simp [y, x]
  have hfail : ¬ IsLapEigenvector (regularExpandGraph G none H) 2
      (Sum.elim (fun v ↦ x v.1) y) := by
    intro heig
    let _ := Classical.decRel (regularExpandGraph G none H).Adj
    have heq := (isLapEigenvector_iff_forall (regularExpandGraph G none H)).mp heig |>.2
      (Sum.inr (Sum.inl 0))
    have hrow : (∑ u : {v : Option (Fin 4) // v ≠ none} ⊕ (Fin 2 ⊕ Fin 2),
        if (regularExpandGraph G none H).Adj (Sum.inr (Sum.inl 0)) u then
          Sum.elim (fun v : {v : Option (Fin 4) // v ≠ none} ↦ x v.1) y (Sum.inr (Sum.inl 0)) -
            Sum.elim (fun v : {v : Option (Fin 4) // v ≠ none} ↦ x v.1) y u else 0) = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
        Finset.sum_eq_single ⟨some 1, by simp⟩
          (fun u _ hu ↦ by
            rcases u with ⟨_ | k, hk⟩
            · exact absurd rfl hk
            · have hk1 : k ≠ 1 := fun h ↦ hu (Subtype.ext (congrArg some h))
              simp [G, hk1])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [G, H, x, y]
    rw [hrow] at heq
    simp [y] at heq
  refine ⟨hconnG, hxG, articulateVec_none _, by rw [hdeg1]; norm_num,
    isLapEigenvector_regularExpandGraph G none (⊤ : SimpleGraph (Fin 2)) hK2reg hxG hsoft,
    hHreg, hharm, hysum, hfail⟩

/-- **Section 4.5 erratum (`ck.tex:760-761`)**: on `G = ⊤ : SimpleGraph (Fin 2)` with `w ≡ 1`,
`lam = 2`, and `x = ![1, -1]`, the unscaled weights `α * w 0 1` and `(1 - α) * w 0 1` printed at
`ck.tex:760-761` fail `IsWeightedLapEigenvector (softSquareGraph G 0 1)` for EVERY `α : ℝ`,
whereas `2 * α` and `2 * (1 - α)` (`isWeightedLapEigenvector_softSquareGraph_alpha`) succeed for all
`α : ℝ`. -/
theorem softSquare_unscaled_weight_fails_and_repaired :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let x : Fin 2 → ℝ := ![1, -1]
    IsWeightedLapEigenvector G w 2 x ∧
      (∀ α : ℝ, ¬ IsWeightedLapEigenvector (softSquareGraph G 0 1)
        (softSquareWeight w 0 1 α (1 - α) α (1 - α)) 2 (softSquareVec x)) ∧
      (∀ α : ℝ, IsWeightedLapEigenvector (softSquareGraph G 0 1)
        (softSquareWeight w 0 1 (2 * α) (2 * (1 - α)) (2 * α) (2 * (1 - α)))
        2 (softSquareVec x)) := by
  intro G w x
  have hGx : IsWeightedLapEigenvector G w 2 x := by
    rw [isWeightedLapEigenvector_iff_forall G (fun _ _ ↦ rfl)]
    refine ⟨fun h ↦ by simpa [x] using congr_fun h 0, fun v ↦ ?_⟩
    fin_cases v <;> simp [G, w, x] <;> norm_num
  have hfail : ∀ α : ℝ, ¬ IsWeightedLapEigenvector (softSquareGraph G 0 1)
      (softSquareWeight w 0 1 α (1 - α) α (1 - α)) 2 (softSquareVec x) := by
    intro α h
    let _ := Classical.decRel (softSquareGraph G 0 1).Adj
    have hw_symm := softSquareWeight_symm (w := w) (fun _ _ ↦ rfl) 0 1 α (1 - α) α (1 - α)
    have heq := (isWeightedLapEigenvector_iff_forall (softSquareGraph G 0 1) hw_symm).mp h |>.2
      (Sum.inl 0)
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] at heq
    have hadj01 : ¬ (G \ SimpleGraph.edge (0 : Fin 2) 1).Adj 0 1 := by
      simp [SimpleGraph.edge_adj]
    simp only [softSquareGraph_adj_inl_inl, softSquareGraph_adj_inl_inr,
      softSquareVec_inl, softSquareVec_inr, sub_zero, softSquareWeight_def, w, x,
      hadj01, (G \ SimpleGraph.edge (0 : Fin 2) 1).loopless.irrefl 0] at heq
    norm_num at heq
  have hgood : ∀ α : ℝ, IsWeightedLapEigenvector (softSquareGraph G 0 1)
      (softSquareWeight w 0 1 (2 * α) (2 * (1 - α)) (2 * α) (2 * (1 - α)))
      2 (softSquareVec x) := by
    intro α
    simpa [w] using isWeightedLapEigenvector_softSquareGraph_alpha G (w := w) (fun _ _ ↦ rfl) hGx
      (show G.Adj 0 1 by decide) (by simp [x]) α
  exact ⟨hGx, hfail, hgood⟩

end Section4Errata

/-! ### Sections 6.2 & 6.3 Errata: `λ`-Subgraphs, Case (iv), and Concrete Matrix Typos -/

section LambdaSubgraphsErrata

/-- Connected `G' = P₄` on `Fin 2 ⊕ Fin 2` for `case_iv_connected_counterexample`. -/
def caseIVG' : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  SimpleGraph.fromRel fun u v ↦ match u, v with
    | Sum.inl 0, Sum.inl 1 => True | Sum.inl 0, Sum.inr 0 => True
    | Sum.inr 0, Sum.inr 1 => True | _, _ => False

private lemma caseIVG'_conn : caseIVG'.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : caseIVG'.Adj (Sum.inl 0) (Sum.inl 1) := by
    simp [caseIVG', SimpleGraph.fromRel_adj]
  have h02 : caseIVG'.Adj (Sum.inl 0) (Sum.inr 0) := by
    simp [caseIVG', SimpleGraph.fromRel_adj]
  have h23 : caseIVG'.Adj (Sum.inr 0) (Sum.inr 1) := by
    simp [caseIVG', SimpleGraph.fromRel_adj]
  have h0 : ∀ w : Fin 2 ⊕ Fin 2, caseIVG'.Reachable (Sum.inl 0) w := by
    rintro (a | b)
    · fin_cases a
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
    · fin_cases b
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
  exact (h0 u).symm.trans (h0 v)

private lemma caseIVG'_eigen_poly [DecidableRel caseIVG'.Adj] {nu : ℝ}
    {v : Fin 2 ⊕ Fin 2 → ℝ} (hv : v ≠ 0) (heig : caseIVG'.lapMatrix ℝ *ᵥ v = nu • v) :
    nu = 0 ∨ nu = 2 ∨ nu ^ 2 - 4 * nu + 2 = 0 := by
  have hrow : ∀ u : Fin 2 ⊕ Fin 2,
      (∑ w : Fin 2 ⊕ Fin 2, if caseIVG'.Adj u w then v u - v w else 0) = nu * v u := fun u ↦ by
    simpa [lapMatrix_mulVec_apply_ite, Pi.smul_apply] using congr_fun heig u
  have h0 := hrow (Sum.inl 0); have h1 := hrow (Sum.inl 1)
  have h2 := hrow (Sum.inr 0); have h3 := hrow (Sum.inr 1)
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, caseIVG'] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have h1' : (1 - nu) * v (Sum.inl 1) = v (Sum.inl 0) := by linarith
  have h3' : (1 - nu) * v (Sum.inr 1) = v (Sum.inr 0) := by linarith
  have hA : (nu ^ 2 - 3 * nu + 1) * v (Sum.inl 0) = (1 - nu) * v (Sum.inr 0) := by
    linear_combination (1 - nu) * h0 + h1'
  have hB : (nu ^ 2 - 3 * nu + 1) * v (Sum.inr 0) = (1 - nu) * v (Sum.inl 0) := by
    linear_combination (1 - nu) * h2 + h3'
  have hpoly : nu * (nu - 2) * (nu ^ 2 - 4 * nu + 2) * v (Sum.inl 0) = 0 := by
    linear_combination (nu ^ 2 - 3 * nu + 1) * hA + (1 - nu) * hB
  rcases mul_eq_zero.mp hpoly with hnu_fac | hv0
  · rcases mul_eq_zero.mp hnu_fac with hnu02 | hq
    · rcases mul_eq_zero.mp hnu02 with h0eq | h2eq
      · exact Or.inl h0eq
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr hq)
  · have hv2 : (1 - nu) * v (Sum.inr 0) = 0 := by rw [hv0, mul_zero] at hA; exact hA.symm
    have hnu1 : nu ≠ 1 := by
      intro h; rw [h] at h3'; rw [h, hv0] at h0 h2; norm_num at h0 h2 h3'
      have hvr0 : v (Sum.inr 0) = 0 := h3'.symm
      rw [hvr0] at h0 h2
      have hv1 : v (Sum.inl 1) = 0 := by linarith
      have hv3 : v (Sum.inr 1) = 0 := by linarith
      exact hv (by ext (a | b) <;> [fin_cases a; fin_cases b] <;> simp [hv0, hv1, hvr0, hv3])
    have hvr0 : v (Sum.inr 0) = 0 := (mul_eq_zero.mp hv2).resolve_left (sub_ne_zero.mpr hnu1.symm)
    have hv1 : v (Sum.inl 1) = 0 := (mul_eq_zero.mp (by rw [hv0] at h1'; exact h1')).resolve_left
      (sub_ne_zero.mpr hnu1.symm)
    have hv3 : v (Sum.inr 1) = 0 := (mul_eq_zero.mp (by rw [hvr0] at h3'; exact h3')).resolve_left
      (sub_ne_zero.mpr hnu1.symm)
    exact absurd (by ext (a | b) <;> [fin_cases a; fin_cases b] <;> simp [hv0, hv1, hvr0, hv3]) hv

/-- **Section 6.2 Case (iv) counterexample (`ck.tex:1208-1210`)**:
With `G = K₄`, `G' = caseIVG'` (`P₄`), `R : Fin 1 → Fin 2 → Prop := fun _ _ ↦ True`, and
`lam = 4 ≠ 0`:
1. `4` is NOT an eigenvalue of `L'`;
2. `L'` and `crossSchurExt R` share NO non-constant eigenvector (every common eigenvector is
   constant);
3. Yet `X' = Sum.elim ![5, -3] ![-3, 1] ≠ 0` solves `(crossSchurExt R + L') X' = 4 • X'` and
   `Sum.elim X X'` is a `4`-eigenvector of the connected graph `subJoinGraph G G' R`. -/
theorem case_iv_connected_counterexample :
    let G : SimpleGraph (Fin 3 ⊕ Fin 1) := ⊤
    let R : Fin 1 → Fin 2 → Prop := fun _ _ ↦ True
    let X : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim ![-1, -1, 1] ![1]
    let X' : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![5, -3] ![-3, 1]
    let _ := Classical.decRel caseIVG'.Adj
    G.Connected ∧ caseIVG'.Connected ∧ (subJoinGraph G caseIVG' R).Connected ∧ (4 : ℝ) ≠ 0 ∧
      IsLapEigenvector G 4 X ∧ ¬ IsLapEigenvalue caseIVG' 4 ∧
      (∀ v : Fin 2 ⊕ Fin 2 → ℝ,
        (∃ ν : ℝ, caseIVG'.lapMatrix ℝ *ᵥ v = ν • v) →
        (∃ μ : ℝ, crossSchurExt R *ᵥ v = μ • v) → ∀ u w, v u = v w) ∧
      X' ≠ 0 ∧ (crossSchurExt R + caseIVG'.lapMatrix ℝ) *ᵥ X' = (4 : ℝ) • X' ∧
      IsLapEigenvector (subJoinGraph G caseIVG' R) 4 (Sum.elim X X') := by
  intro G R X X' _
  let _ : ∀ i j, Decidable (R i j) := fun _ _ ↦ Classical.dec _
  let _ := Classical.decRel (subJoinGraph G caseIVG' R).Adj
  have hL : ∀ i : Fin 1, ∃ j : Fin 2, R i j := fun _ ↦ ⟨0, trivial⟩
  have hΔ : crossSchurMatrix R = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    ext j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;>
      simp [R, crossSchurMatrix_apply hL, crossDegLeft_apply_same] <;> norm_num
  have hGconn : G.Connected := SimpleGraph.connected_top
  have hconnAll : (subJoinGraph G caseIVG' R).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hbridge : (subJoinGraph G caseIVG' R).Adj
        (Sum.inl (Sum.inr 0)) (Sum.inr (Sum.inl 0)) := by simp [R]
    have hleft : ∀ a : Fin 3 ⊕ Fin 1,
        (subJoinGraph G caseIVG' R).Reachable (Sum.inl (Sum.inr 0)) (Sum.inl a) := fun a ↦
      (hGconn (Sum.inr 0) a).map
        { toFun := Sum.inl, map_rel' := fun {_ _} h ↦ by simpa using h }
    have hright : ∀ b : Fin 2 ⊕ Fin 2,
        (subJoinGraph G caseIVG' R).Reachable (Sum.inr (Sum.inl 0)) (Sum.inr b) := fun b ↦
      (caseIVG'_conn (Sum.inl 0) b).map
        { toFun := Sum.inr, map_rel' := fun {_ _} h ↦ by simpa using h }
    have hroot : ∀ w, (subJoinGraph G caseIVG' R).Reachable (Sum.inl (Sum.inr 0)) w := by
      rintro (a | b)
      · exact hleft a
      · exact hbridge.reachable.trans (hright b)
    exact (hroot u).symm.trans (hroot v)
  have hGX : IsLapEigenvector G 4 X := by
    rw [isLapEigenvector_iff_forall]
    refine ⟨fun h0 ↦ by simpa [X] using congr_fun h0 (Sum.inr 0), fun v ↦ ?_⟩
    rcases v with a | i
    · fin_cases a <;> simp [G, X, Fintype.sum_sum_type, Fin.sum_univ_three] <;> norm_num
    · fin_cases i; simp [G, X, Fintype.sum_sum_type, Fin.sum_univ_three]; norm_num
  have hnot4 : ¬ IsLapEigenvalue caseIVG' 4 := by
    rw [isLapEigenvalue_iff]
    rintro ⟨v, hv⟩
    rcases caseIVG'_eigen_poly hv.ne_zero hv.mulVec_eq with h0 | h2 | hq <;> norm_num at *
  have hno_common : ∀ v : Fin 2 ⊕ Fin 2 → ℝ,
      (∃ ν : ℝ, caseIVG'.lapMatrix ℝ *ᵥ v = ν • v) →
      (∃ μ : ℝ, crossSchurExt R *ᵥ v = μ • v) → ∀ u w, v u = v w := by
    rintro v ⟨ν, hLv⟩ ⟨μ, hΔv⟩ u w
    have hΔr : ∀ j : Fin 2 ⊕ Fin 2, (crossSchurExt R *ᵥ v) j = μ * v j := fun j ↦ by
      have hj := congr_fun hΔv j; simpa using hj
    have hLr : ∀ j : Fin 2 ⊕ Fin 2,
        (∑ k : Fin 2 ⊕ Fin 2, if caseIVG'.Adj j k then v j - v k else 0) = ν * v j := fun j ↦ by
      simpa [lapMatrix_mulVec_apply_ite, Pi.smul_apply] using congr_fun hLv j
    have hΔ2 := hΔr (Sum.inr 0); have hΔ3 := hΔr (Sum.inr 1)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      crossSchurExt_apply_inr_inl, crossSchurExt_apply_inr_inr, zero_mul, add_zero] at hΔ2 hΔ3
    have hΔ0 := hΔr (Sum.inl 0); have hΔ1 := hΔr (Sum.inl 1)
    have hΔ0' : (1 / 2 : ℝ) * (v (Sum.inl 0) - v (Sum.inl 1)) = μ * v (Sum.inl 0) := by
      have ht := hΔ0; rw [← sum_elim_eq_self v, crossSchurExt_mulVec, hΔ] at ht
      simp [dotProduct, Fin.sum_univ_two] at ht; linarith
    have hΔ1' : (1 / 2 : ℝ) * (v (Sum.inl 1) - v (Sum.inl 0)) = μ * v (Sum.inl 1) := by
      have ht := hΔ1; rw [← sum_elim_eq_self v, crossSchurExt_mulVec, hΔ] at ht
      simp [dotProduct, Fin.sum_univ_two] at ht; linarith
    have hL0 := hLr (Sum.inl 0); have hL1 := hLr (Sum.inl 1)
    have hL2 := hLr (Sum.inr 0); have hL3 := hLr (Sum.inr 1)
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, caseIVG'] at hL0 hL1 hL2 hL3
    norm_num at hL0 hL1 hL2 hL3
    by_cases hμ : μ = 0
    · subst hμ; rw [zero_mul] at hΔ0'
      have heq01 : v (Sum.inl 0) = v (Sum.inl 1) := by linarith
      rw [heq01, sub_self] at hL1
      rcases mul_eq_zero.mp hL1.symm with hν | hv1
      · subst hν; simp only [zero_smul] at hLv
        exact (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable (G := caseIVG')).mp
          hLv u w (caseIVG'_conn u w)
      · have hv0 : v (Sum.inl 0) = 0 := by linarith
        rw [hv0, hv1, mul_zero] at hL0
        have hv2 : v (Sum.inr 0) = 0 := by linarith
        rw [hv0, hv2, mul_zero] at hL2
        have hv3 : v (Sum.inr 1) = 0 := by linarith
        rcases u with a | b <;> rcases w with c | d <;>
          [fin_cases a <;> fin_cases c; fin_cases a <;> fin_cases d;
           fin_cases b <;> fin_cases c; fin_cases b <;> fin_cases d] <;> simp [hv0, hv1, hv2, hv3]
    · have hv2 : v (Sum.inr 0) = 0 := (mul_eq_zero.mp hΔ2.symm).resolve_left hμ
      have hv3 : v (Sum.inr 1) = 0 := (mul_eq_zero.mp hΔ3.symm).resolve_left hμ
      have hsum01 : v (Sum.inl 0) + v (Sum.inl 1) = 0 :=
        (mul_eq_zero.mp (by linarith : μ * (v (Sum.inl 0) + v (Sum.inl 1)) = 0)).resolve_left hμ
      rw [hv2, hv3, mul_zero] at hL2
      have hv0 : v (Sum.inl 0) = 0 := by linarith
      have hv1 : v (Sum.inl 1) = 0 := by linarith
      rcases u with a | b <;> rcases w with c | d <;>
        [fin_cases a <;> fin_cases c; fin_cases a <;> fin_cases d;
         fin_cases b <;> fin_cases c; fin_cases b <;> fin_cases d] <;> simp [hv0, hv1, hv2, hv3]
  have hX'ne : X' ≠ 0 := fun h ↦ by have h3 := congr_fun h (Sum.inr 1); simp [X'] at h3
  have hclosed : (crossSchurExt R + caseIVG'.lapMatrix ℝ) *ᵥ X' = (4 : ℝ) • X' := by
    rw [Matrix.add_mulVec]; ext (j | c)
    · have hc : (crossSchurExt R *ᵥ X') (Sum.inl j) =
          (crossSchurMatrix R *ᵥ (X' ∘ Sum.inl)) j := by
        rw [← sum_elim_eq_self X', crossSchurExt_mulVec]; rfl
      rw [Pi.add_apply, hc, hΔ, lapMatrix_mulVec_apply_ite, Fintype.sum_sum_type,
        Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> simp [caseIVG', X', Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · have hc : (crossSchurExt R *ᵥ X') (Sum.inr c) = 0 := by
        rw [← sum_elim_eq_self X', crossSchurExt_mulVec]; rfl
      rw [Pi.add_apply, hc, zero_add, lapMatrix_mulVec_apply_ite, Fintype.sum_sum_type,
        Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      fin_cases c <;> simp [caseIVG', X'] <;> norm_num
  have hfull : IsLapEigenvector (subJoinGraph G caseIVG' R) 4 (Sum.elim X X') := by
    rw [isLapEigenvector_iff]
    refine ⟨fun h0 ↦ by have h := congr_fun h0 (Sum.inl (Sum.inr 0)); simp [X] at h, ?_⟩
    rw [subJoinGraph_lapMatrix_mulVec_elim]
    have hL' : caseIVG'.lapMatrix ℝ *ᵥ X' +
        Sum.elim (crossDegRight R *ᵥ (X' ∘ Sum.inl) - (crossAdjMatrix R)ᵀ *ᵥ (X ∘ Sum.inr)) 0 =
        (4 : ℝ) • X' := by
      have ha : crossDegLeft R *ᵥ (X ∘ Sum.inr) = crossAdjMatrix R *ᵥ (X' ∘ Sum.inl) := by
        ext i; fin_cases i
        simp [R, X, X', Matrix.mulVec, dotProduct, Fin.sum_univ_two, crossDegLeft_apply_same]
        norm_num
      have hschur : Sum.elim (crossDegRight R *ᵥ (X' ∘ Sum.inl) -
          (crossAdjMatrix R)ᵀ *ᵥ (X ∘ Sum.inr)) 0 = crossSchurExt R *ᵥ X' := by
        have hx' : (crossDegLeft R)⁻¹ *ᵥ (crossAdjMatrix R *ᵥ (X' ∘ Sum.inl)) = X ∘ Sum.inr := by
          rw [← ha, crossDegLeft_inv_mulVec_cancel hL]
        ext (j | c)
        · rw [← sum_elim_eq_self X', crossSchurExt_mulVec, Sum.elim_inl, Sum.elim_inl,
            sum_elim_eq_self, crossSchurMatrix_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, hx']
        · rw [← sum_elim_eq_self X', crossSchurExt_mulVec]; rfl
      rw [hschur, add_comm, ← Matrix.add_mulVec, hclosed]
    have hG_top : G.lapMatrix ℝ *ᵥ X +
        Sum.elim (0 : Fin 3 → ℝ)
          (crossDegLeft R *ᵥ (X ∘ Sum.inr) - crossAdjMatrix R *ᵥ (X' ∘ Sum.inl)) =
        (4 : ℝ) • X := by
      have ha : crossDegLeft R *ᵥ (X ∘ Sum.inr) - crossAdjMatrix R *ᵥ (X' ∘ Sum.inl) = 0 := by
        ext i; fin_cases i
        simp [R, X, X', Matrix.mulVec, dotProduct, Fin.sum_univ_two, crossDegLeft_apply_same]
        norm_num
      rw [ha, show Sum.elim (0 : Fin 3 → ℝ) (0 : Fin 1 → ℝ) = (0 : Fin 3 ⊕ Fin 1 → ℝ) by
        ext (a | i) <;> simp, add_zero, hGX.mulVec_eq]
    rw [show (X ∘ Sum.inr) = ![1] by rfl, show (X' ∘ Sum.inl) = ![5, -3] by rfl] at hL' hG_top
    dsimp only [X, X'] at hL' hG_top
    rw [sub_eq_neg_add, ← Matrix.neg_mulVec] at hL'
    rw [hG_top, hL']; ext (u | v) <;> rfl
  exact ⟨hGconn, caseIVG'_conn, hconnAll, by norm_num, hGX, hnot4, hno_common, hX'ne,
    hclosed, hfull⟩

private lemma orthonormal_complete {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V_eig : ι → (ι → ℝ)) (hV : ∀ i k : ι, V_eig i ⬝ᵥ V_eig k = if i = k then 1 else 0)
    (x : ι → ℝ) : x = ∑ i : ι, (x ⬝ᵥ V_eig i) • V_eig i := by
  have hli : LinearIndependent ℝ V_eig := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have hi := congr_arg (· ⬝ᵥ V_eig i) hg
    rw [sum_dotProduct, zero_dotProduct] at hi
    simpa [smul_dotProduct, hV, mul_ite] using hi
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range V_eig) := by
    have hfr := finrank_span_eq_card hli
    exact le_of_eq (Submodule.eq_top_of_finrank_eq
      (by rw [hfr, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
        smul_eq_mul, mul_one, Finset.card_univ])).symm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hsp (Submodule.mem_top : x ∈ ⊤))
  subst hc; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hic : (∑ j : ι, c j • V_eig j) ⬝ᵥ V_eig i = c i := by
    rw [sum_dotProduct]; simp [smul_dotProduct, hV, mul_ite]
  rw [hic]

/-- **Section 6.2 Case (iv) printed projection equations refutation (`ck.tex:1224, 1228`)**:
On `caseIVG'` and `R = fun _ _ ↦ True`, for ANY orthonormal eigenbases `(V_eig, W_eig)`
(existence guaranteed by `exists_orthonormal_eigenbasis_lapMatrix_and_crossSchurExt`), expanding
`X' = Sum.elim ![5, -3] ![-3, 1]` as `∑ i, α i • V_eig i` gives an index `m` with `α m ≠ 0` and
`ν m ≠ 0` where BOTH printed Eq. `ck.tex:1224` and printed Eq. `ck.tex:1228` fail. -/
theorem case_iv_printed_projection_eqs_false :
    let R : Fin 1 → Fin 2 → Prop := fun _ _ ↦ True
    let X' : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![5, -3] ![-3, 1]
    let _ := Classical.decRel caseIVG'.Adj
    ∀ (V_eig W_eig : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2 → ℝ)) (ν μ : Fin 2 ⊕ Fin 2 → ℝ),
      (∀ i k, V_eig i ⬝ᵥ V_eig k = if i = k then 1 else 0) →
      (∀ x, x = ∑ j, (x ⬝ᵥ W_eig j) • W_eig j) →
      (∀ i, caseIVG'.lapMatrix ℝ *ᵥ V_eig i = ν i • V_eig i) →
      (∀ j, crossSchurExt R *ᵥ W_eig j = μ j • W_eig j) →
      let α : Fin 2 ⊕ Fin 2 → ℝ := fun i ↦ X' ⬝ᵥ V_eig i
      let q : (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) → ℝ := fun k j ↦ V_eig k ⬝ᵥ W_eig j
      ∃ m : Fin 2 ⊕ Fin 2, α m ≠ 0 ∧ ν m ≠ 0 ∧
        α m * ν m + α m * ∑ j, q m j * μ j * q m j ≠ 4 * α m * ν m ∧
        ∑ j, q m j * μ j * q m j ≠ (4 - 1) * ν m := by
  intro R X' _ V_eig W_eig ν μ hV_orth hW_comp hV_eig hW_eig α q
  let _ : ∀ i j, Decidable (R i j) := fun _ _ ↦ Classical.dec _
  have hX'_comp : X' = ∑ i : Fin 2 ⊕ Fin 2, α i • V_eig i :=
    orthonormal_complete V_eig hV_orth X'
  have hLX'_ne : caseIVG'.lapMatrix ℝ *ᵥ X' ≠ 0 := by
    intro h0
    have h3 := congr_fun h0 (Sum.inr 1)
    rw [lapMatrix_mulVec_apply_ite, Fintype.sum_sum_type, Fin.sum_univ_two] at h3
    simp [caseIVG', X'] at h3; norm_num at h3
  have hex : ∃ m : Fin 2 ⊕ Fin 2, α m * ν m ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hzero : caseIVG'.lapMatrix ℝ *ᵥ X' = 0 := by
      conv_lhs => rw [hX'_comp, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hV_eig i, smul_smul, hnone i, zero_smul]
    exact hLX'_ne hzero
  obtain ⟨m, hm⟩ := hex
  have hαm : α m ≠ 0 := (mul_ne_zero_iff.mp hm).1
  have hνm : ν m ≠ 0 := (mul_ne_zero_iff.mp hm).2
  have hVm_ne : V_eig m ≠ 0 := fun h ↦ by
    have h1 := hV_orth m m; simp [h] at h1
  have hν_nonneg : 0 ≤ ν m := by
    have hpsd := (SimpleGraph.posSemidef_lapMatrix ℝ caseIVG').dotProduct_mulVec_nonneg (V_eig m)
    simp only [hV_eig m, dotProduct_smul, smul_eq_mul, star_trivial] at hpsd
    rw [hV_orth m m, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one] at hpsd
    exact hpsd
  have hν_gt_half : (1 / 2 : ℝ) < ν m := by
    rcases caseIVG'_eigen_poly hVm_ne (hV_eig m) with h0 | h2 | hq
    · exact absurd h0 hνm
    · linarith
    · by_contra hle; push Not at hle
      nlinarith [show 0 < (1 / 2 - ν m) * (7 / 2 - ν m) + 1 / 4 by nlinarith]
  have hq_eq : ∑ j, q m j * μ j * q m j = V_eig m ⬝ᵥ (crossSchurExt R *ᵥ V_eig m) := by
    calc ∑ j, q m j * μ j * q m j
        = ∑ j, (V_eig m ⬝ᵥ W_eig j) * (μ j * (V_eig m ⬝ᵥ W_eig j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [q]; ring
      _ = V_eig m ⬝ᵥ (crossSchurExt R *ᵥ ∑ j, (V_eig m ⬝ᵥ W_eig j) • W_eig j) := by
            rw [Matrix.mulVec_sum, dotProduct_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mulVec_smul, hW_eig j, smul_smul, dotProduct_smul, smul_eq_mul]
            ring
      _ = V_eig m ⬝ᵥ (crossSchurExt R *ᵥ V_eig m) := by rw [← hW_comp (V_eig m)]
  have hL : ∀ i : Fin 1, ∃ j : Fin 2, R i j := fun _ ↦ ⟨0, trivial⟩
  have hΔ : crossSchurMatrix R = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    ext j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;>
      simp [R, crossSchurMatrix_apply hL, crossDegLeft_apply_same] <;> norm_num
  have hΔ_le : V_eig m ⬝ᵥ (crossSchurExt R *ᵥ V_eig m) ≤ 1 := by
    have hv1 : V_eig m ⬝ᵥ V_eig m = 1 := by simpa using hV_orth m m
    have hquad : V_eig m ⬝ᵥ (crossSchurExt R *ᵥ V_eig m) =
        (1 / 2 : ℝ) * (V_eig m (Sum.inl 0) - V_eig m (Sum.inl 1)) ^ 2 := by
      rw [← sum_elim_eq_self (V_eig m), crossSchurExt_mulVec, hΔ]
      simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    have hnorm : V_eig m ⬝ᵥ V_eig m =
        V_eig m (Sum.inl 0) ^ 2 + V_eig m (Sum.inl 1) ^ 2 +
          (V_eig m (Sum.inr 0) ^ 2 + V_eig m (Sum.inr 1) ^ 2) := by
      simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    rw [hquad]
    nlinarith [sq_nonneg (V_eig m (Sum.inl 0) + V_eig m (Sum.inl 1)),
      sq_nonneg (V_eig m (Sum.inr 0)), sq_nonneg (V_eig m (Sum.inr 1))]
  have h1228 : ∑ j, q m j * μ j * q m j ≠ (4 - 1) * ν m := by linarith
  have h1224 : α m * ν m + α m * ∑ j, q m j * μ j * q m j ≠ 4 * α m * ν m := fun h ↦
    h1228 (mul_left_cancel₀ hαm (by linear_combination h))
  exact ⟨m, hαm, hνm, h1224, h1228⟩

/-- Summary of Section 6.2 & 6.3 errata (`ck.tex:1095-1197, 1250-1346`):
Theorem 6.5 (`p = 1` soft & `p > 1`), rational Schur eigenvalue `2 / 3`, Theorem 6.7 (`Δ ≠ 0`
and `|B₁| ≠ |B₂|`), and Fig. 13 / Fig. 14 matrix/dimension typos. -/
theorem sec62_and_sec63_errata_summary :
    (let G : SimpleGraph (Fin 2 ⊕ Fin 1) :=
      SimpleGraph.fromRel fun u v ↦ match u, v with | Sum.inl _, Sum.inr _ => True | _, _ => False
     let G' : SimpleGraph (Fin 1 ⊕ Empty) := ⊥
     let R : Fin 1 → Fin 1 → Prop := fun _ _ ↦ True
     let X : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![1, -1] ![0]
     let X₁ : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![1, 0] ![0]
     let X₂ : Fin 1 ⊕ Empty → ℝ := Sum.elim ![-1] Empty.elim
     IsLapEigenvector G 1 X ∧ IsLapEigenvector (subJoinGraph G G' R) 1 (Sum.elim X₁ X₂) ∧
       ¬ (∃ α : ℝ, X₁ = α • X)) ∧
    (let R : Fin 2 → Fin 4 → Prop := fun i j ↦
       (i = 0 ∧ j.val < 3) ∨ (i = 1 ∧ (j.val < 2 ∨ j.val = 3))
     let v : Fin 4 → ℝ := ![0, 0, 1, -1]
     v ≠ 0 ∧ crossSchurMatrix R *ᵥ v = ((2 : ℝ) / 3) • v ∧
       ¬ (∃ m : ℤ, (2 : ℝ) / 3 = m) ∧ ¬ Irrational ((2 : ℝ) / 3)) ∧
    (let R : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
     crossSchurMatrix R = 0 ∧ Fintype.card (Fin 2) ≠ Fintype.card (Fin 1)) ∧
    ((let e : Fin 3 ≃ (Fin 2 ⊕ Fin 1) := fig13LeftG_iso_pathGraph.symm.toEquiv
      (let _ := Classical.decRel fig13LeftG.Adj
       (fig13LeftG.lapMatrix ℝ).submatrix e e) 1 0 = -1) ∧
     Fintype.card (Fin 2 ⊕ Fin 2) = 4) :=
  ⟨⟨thm65_counterexample_soft.1, thm65_counterexample_soft.2.2.1,
     thm65_counterexample_soft.2.2.2.1⟩,
   crossSchurMatrix_rational_noninteger_eigenvalue,
   ⟨thm67_counterexample_surj.1, thm67_counterexample_surj.2.2.2.1⟩,
   ⟨by have hM := fig13LeftG_lapMatrix_eq; dsimp only at hM ⊢; rw [hM]; norm_num, rfl⟩⟩

/-- **Section 6.3 concrete matrix & dimension errata (`ck.tex:1250-1254, 1289-1293, 1340-1344`)**:
1. Fig. 13 left (`ck.tex:1250-1254`): the printed `3 × 3` matrix `L_printed` has wrong rows 2 and 3
   (`(0, 1, 1)` and `(-1, -1, 2)` vs true `[-1, 2, -1]` and `[0, -1, 1]` of `P₃`), hence is
   asymmetric (`L_printed 0 1 ≠ L_printed 1 0` and `L_printed 0 2 ≠ L_printed 2 0`), fails
   `L_printed *ᵥ 1 = 0`, and differs from the true Laplacian `(fig13LeftG.lapMatrix ℝ).submatrix`.
2. Fig. 13 right (`ck.tex:1289-1293`): `b` is printed as a `3 × 4` matrix (`p × n'`) instead of
   the `3 × 3` identity `I₃` (`p × p' = 3 × 3`), whereas `crossAdjMatrix fig13RightR = 1` on
   `Fin 3` yields `crossSchurMatrix fig13RightR = 0` (`3 ≠ 4`, so `bᵀ a⁻¹ b` would be `4 × 4`
   against `3 × 3` `c`).
3. Fig. 14 (`ck.tex:1340-1344`): `bar{Δ}` is printed as `3 × 3` instead of `4 × 4` on `Fin 2 ⊕
   Fin 2` (`4 ≠ 3`), whereas the exact `4 × 4` matrix `crossSchurExt fig14R` has trailing zero
   row/column and satisfies `(crossSchurExt fig14R + L') *ᵥ fig14X' = 2 • fig14X'`. -/
theorem sec63_concrete_matrix_errata :
    (let L_printed : Matrix (Fin 3) (Fin 3) ℝ :=
       Matrix.of ![![1, -1, 0], ![0, 1, 1], ![-1, -1, 2]]
     let eL : Fin 3 ≃ (Fin 2 ⊕ Fin 1) := fig13LeftG_iso_pathGraph.symm.toEquiv
     let L_true : Matrix (Fin 3) (Fin 3) ℝ :=
       let _ := Classical.decRel fig13LeftG.Adj; (fig13LeftG.lapMatrix ℝ).submatrix eL eL
     ¬ L_printed.IsSymm ∧ (L_printed *ᵥ (1 : Fin 3 → ℝ)) 1 ≠ 0 ∧
       L_printed 1 0 ≠ L_true 1 0 ∧ L_printed 2 0 ≠ L_true 2 0 ∧
       L_true = Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]]) ∧
    (Fintype.card (Fin 3) ≠ Fintype.card (Fin 3 ⊕ Fin 1) ∧
       crossAdjMatrix fig13RightR = (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
       crossSchurMatrix fig13RightR = 0) ∧
    (Fintype.card (Fin 2 ⊕ Fin 2) = 4 ∧ Fintype.card (Fin 2 ⊕ Fin 2) ≠ 3 ∧
      (let e14 : Fin 4 ≃ (Fin 2 ⊕ Fin 2) := fig14G'_iso_starGraph.symm.toEquiv
       (crossSchurExt fig14R : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).submatrix e14 e14 =
         Matrix.of ![![1 / 2, -1 / 2, 0, 0], ![-1 / 2, 1 / 2, 0, 0],
           ![0, 0, 0, 0], ![0, 0, 0, 0]]) ∧
      (let _ := Classical.decRel fig14G'.Adj
       (crossSchurExt fig14R + fig14G'.lapMatrix ℝ) *ᵥ fig14X' = (2 : ℝ) • fig14X')) := by
  refine ⟨?_, ⟨by decide, fig13Right_example.2.2.1, fig13Right_example.2.2.2.1⟩,
    ⟨rfl, by decide, fig14_example.2.2.2.1, fig14_example.2.2.2.2.2.2.1⟩⟩
  intro L_printed eL L_true
  have htrue : L_true = Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]] :=
    fig13LeftG_lapMatrix_eq
  refine ⟨fun hsym ↦ ?_, ?_, ?_, ?_, htrue⟩
  · have h01 := congr_fun (congr_fun hsym 0) 1
    simp [L_printed] at h01
  · simp [L_printed, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [htrue]; simp [L_printed]
  · rw [htrue]; simp [L_printed]

end LambdaSubgraphsErrata

/-! ### Sections 6.5–6.11 & Appendix A/B Errata -/

section LandscapeAndCatalogErrata

/-- **Sections 6.5–6.11 errata (`ck.tex:1428-1595`)**:
1. `5.5` is `2`-soft (non-minimal since `C₄ ⊑ 5.5`) and has no copy in `6.104`, while `5.1` is
   not `2`-soft (`ck.tex:1428-1430`);
2. `5.3` is not `3`-soft (`ck.tex:1468`); `6.2` is not minimal `6`-soft (`ck.tex:1511-1512`);
3. Minimal `2`-soft graphs are not unique (`C₈ ≄g C₄`), and distinct minimal `λ`-soft counts
   up to `6` vertices are `(1, 1, 3, 3, 3, 3)` vs `(1, 1, 2, 2, 4, -)` (`ck.tex:1580-1582`);
4. Three recipes in `ck.tex:1584-1587` produce the single graph `5.15`, and systematic `(λ+1)` rules
   need not preserve minimality (`ck.tex:1590-1595`). -/
theorem sec65_to_sec611_errata_summary :
    (IsLambdaSoftGraph graph5_5 2 ∧ ¬ IsLambdaSoftMinimal graph5_5 2) ∧
      ¬ IsLambdaSoftGraph graph5_1 2 ∧
      IsEmpty (SimpleGraph.Copy graph5_5 graph6_104) ∧
      ¬ IsLambdaSoftGraph graph5_3 3 ∧ ¬ IsLambdaSoftMinimal graph6_2 6 ∧
      IsLambdaSoftMinimal (SimpleGraph.cycleGraph 8) 2 ∧
      ¬ Nonempty (SimpleGraph.cycleGraph 8 ≃g SimpleGraph.cycleGraph 4) ∧
      (∀ lam : Fin 6,
        let _ := Classical.decPred fun k : Fin 30 ↦
          IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)
        let _ := Classical.decPred fun idx : Fin 113 ↦
          idx.1 ≠ 86 ∧ idx.1 ≠ 112 ∧ IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)
        (Finset.univ.filter fun k : Fin 30 ↦
          IsLambdaSoftMinimal (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)).card +
        (Finset.univ.filter fun idx : Fin 113 ↦
          idx.1 ≠ 86 ∧ idx.1 ≠ 112 ∧
            IsLambdaSoftMinimal (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)).card =
        (![1, 1, 3, 3, 3, 3] : Fin 6 → ℕ) lam) ∧
      Nonempty (insertSoftNodesGraph graph5_5 (SimpleGraph.edge (0 : Fin 4) 2) 1 ≃g graph5_15) ∧
      Nonempty (insertSoftNodesGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 3 ≃g
        graph5_15) ∧
      Nonempty (SimpleGraph.coneGraph (SimpleGraph.starGraph (0 : Fin 4)) ≃g graph5_15) ∧
      (IsLambdaSoftGraph graph5_11 5 ∧ ¬ IsLambdaSoftMinimal graph5_11 5) := by
  have h51 : ¬ IsLambdaSoftGraph graph5_1 2 := by
    rw [show (2 : ℝ) = (((1 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph5_iff 0 1]
    decide
  exact ⟨⟨isLambdaSoftGraph_graph6_104_two.2.1, isLambdaSoftGraph_graph6_104_two.2.2⟩,
    h51, isEmpty_copy_graph5_5_graph6_104, isLambdaSoftGraph_graph5_3_three_not.2,
    not_isLambdaSoftMinimal_graph6_2_six.2, isLambdaSoftMinimal_cycleGraph_eight_and_ne.1,
    isLambdaSoftMinimal_cycleGraph_eight_and_ne.2, crsGraph5_6_distinct_minimal_card,
    ⟨insertSoftNodesGraph5_5_02IsoGraph5_15⟩, ⟨insertSoftNodesK2_3IsoGraph5_15⟩,
    ⟨coneStar4IsoGraph5_15⟩, systematic_rules_nonminimal_witnesses.2.1⟩

/-- **Section 6.10 & `Table tab7aa` errata (`ck.tex:1538-1543, 1564`)**:
1. On `graph5_30` (`P₅`), every eigenvector affording `(3 + √5)/2` or `(3 - √5)/2` has `x 2 = 0`
   and `x 3 ≠ 0`, refuting `tab7aa`'s copy-pasted `5.21` eigenvectors (which vanish at index `3`).
2. `P₅`'s eigenvalues satisfy `0 < (3 - √5)/2 < (5 - √5)/2 < (3 + √5)/2 < (5 + √5)/2`, so
   `(3 - √5)/2` is `λ₂` (not `λ₅`), while `(7 - √5)/2` is `λ₃` and `(7 + √5)/2` is `λ₅` on `5.21`.
3. `graph5_21` has `5` vertices and arises from `P₅` by adding an alternate perfect matching
   (`graph5_21IsoPathSup`), whereas inserting `k ≥ 1` soft nodes increases vertex count and
   shifts `(3 ± √5)/2` by `1 ≠ 2` when `k = 1`. -/
theorem tab7aa_graph5_30_and_5_21_errata :
    (∀ lam : ℝ, lam ^ 2 - 3 * lam + 1 = 0 → ∀ x : Fin 5 → ℝ,
      IsLapEigenvector graph5_30 lam x → x 2 = 0 ∧ x 3 ≠ 0) ∧
      ((0 : ℝ) < (3 - Real.sqrt 5) / 2 ∧ (3 - Real.sqrt 5) / 2 < (5 - Real.sqrt 5) / 2 ∧
        (5 - Real.sqrt 5) / 2 < (3 + Real.sqrt 5) / 2 ∧
        (3 + Real.sqrt 5) / 2 < (5 + Real.sqrt 5) / 2) ∧
      ((0 : ℝ) < (5 - Real.sqrt 5) / 2 ∧ (5 - Real.sqrt 5) / 2 < (7 - Real.sqrt 5) / 2 ∧
        (7 - Real.sqrt 5) / 2 < (5 + Real.sqrt 5) / 2 ∧
        (5 + Real.sqrt 5) / 2 < (7 + Real.sqrt 5) / 2) ∧
      Nonempty ((SimpleGraph.pathGraph 5 ⊔ mkFinGraph 5 [(0, 4), (1, 3)]) ≃g graph5_21) ∧
      (Fintype.card (Fin 5) = 5 ∧ (3 + Real.sqrt 5) / 2 + 1 ≠ (7 + Real.sqrt 5) / 2) := by
  have h5_lt : Real.sqrt 5 < 3 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h5_gt : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  refine ⟨fun lam hlam x hx ↦ ?_,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨graph5_21IsoPathSup⟩, ⟨Fintype.card_fin 5, by intro h; linarith⟩⟩
  have hrow : ∀ i : Fin 5,
      (∑ j : Fin 5, if graph5_30.Adj i j then x i - x j else 0) = lam * x i := fun i ↦ by
    simpa [lapMatrix_mulVec_apply_ite, Pi.smul_apply] using congr_fun hx.mulVec_eq i
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
  have h3 := hrow 3; have h4 := hrow 4
  have hadj : ∀ a b : Fin 5, graph5_30.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨ (a = 2 ∧ (b = 1 ∨ b = 3)) ∨
        (a = 3 ∧ (b = 2 ∨ b = 4)) ∨ (a = 4 ∧ b = 3) := by
    intro a b; revert a b; decide
  simp only [Fin.sum_univ_five, hadj] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  have h1' : x 1 = (1 - lam) * x 0 := by linarith
  have h2_0 : x 2 = (lam ^ 2 - 3 * lam + 1) * x 0 := by linear_combination -h1 - (2 - lam) * h0
  have hx2 : x 2 = 0 := by rw [h2_0, hlam, zero_mul]
  refine ⟨hx2, fun hx3 ↦ hx.ne_zero ?_⟩
  have hx4 : x 4 = 0 := by
    have hlam1 : 1 - lam ≠ 0 := fun h ↦ by
      have hlam_eq : lam = 1 := by linarith
      rw [hlam_eq] at hlam; norm_num at hlam
    exact (mul_eq_zero.mp (by linarith : (1 - lam) * x 4 = 0)).resolve_left hlam1
  rw [hx2, hx3, mul_zero] at h2
  have hx1 : x 1 = 0 := by linarith
  rw [hx1, hx2, mul_zero] at h1
  have hx0 : x 0 = 0 := by linarith
  ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]

/-- **Appendix A & B mathematical and catalog errata summary (`ck.tex:1728, 1853-2322`)**:
1. `6.86 = 6.87`, `6.87B ≃g 6.91`, while `6.104` (misprinted `103` at `ck.tex:1885`) differs from
   `6.103`;
2. `6.74` has no `2`-eigenvector; `6.92` has a `2`-eigenvector but is not `2`-soft;
3. Printed vectors for `5.13@3`, `6.49@4`, `6.9@6` fail under all vertex permutations while
   repaired sign-flipped vectors verify softness;
4. Missing-comma entries `5.15@2` (`[1, 0, 1, 0, -2]`, `ck.tex:1993`) and `6.61@4`
   (`[0, 0, 0, -2, 1, 1]`, `ck.tex:2203`) hold under the restored commas (with permutation);
5. `tab5` (`ck.tex:2067-2078`) cannot derive `3s` graphs from `5.3` (`¬ IsLambdaSoftGraph 5.3 3`),
   and `5.22` (`K_{2,3}`) contains no copy of `5.2` (`K₃`) either (`isLambdaSoftMinimal_graph5_22`);
6. Omitted `1s..6s` pairs such as `5.4 = K₄` at `λ = 4` (`extraAppB5Rows_valid`) and `6.102@1`
   (`extraAppB6Rows_valid`) are genuinely `λ`-soft. -/
theorem appendixA_and_B_errata_summary :
    (graph6_86 = graph6_87 ∧ Nonempty (graph6_87B ≃g graph6_91) ∧
      crs6Edges 103 ≠ crs6Edges 102 ∧ ¬ Nonempty (graph6_103 ≃g graph6_104)) ∧
    (¬ IsLambdaGraph graph6_74 2 ∧ ¬ IsLambdaSoftGraph graph6_74 2) ∧
    (IsLambdaGraph graph6_92 2 ∧ ¬ IsLambdaSoftGraph graph6_92 2) ∧
    ((∀ p : Equiv.Perm (Fin 5),
        ¬ IsLapEigenvector graph5_13 3 (fun i ↦ (![-1, 0, 0, -1, 0] : Fin 5 → ℝ) (p i))) ∧
      IsLapEigenvector graph5_13 3 ![-1, 0, 0, 1, 0]) ∧
    ((∀ p : Equiv.Perm (Fin 6),
        ¬ IsLapEigenvector graph6_49 4 (fun i ↦ (![-1, 0, 0, 0, 0, -1] : Fin 6 → ℝ) (p i))) ∧
      IsLapEigenvector graph6_49 4 ![-1, 0, 0, 0, 0, 1]) ∧
    ((∀ p : Equiv.Perm (Fin 6),
        ¬ IsLapEigenvector graph6_9 6 (fun i ↦ (![1, 1, 0, -1, 1, 0] : Fin 6 → ℝ) (p i))) ∧
      IsLapEigenvector graph6_9 6 ![-1, 1, 0, -1, 1, 0]) ∧
    (IsLambdaSoftGraph graph5_15 2 ∧ IsLambdaSoftGraph graph6_61 4) ∧
    (¬ IsLambdaSoftGraph graph5_3 3 ∧ IsEmpty (SimpleGraph.Copy graph5_2 graph5_22)) ∧
    (IsLambdaSoftGraph (crsGraph5 3) 4 ∧ IsLambdaSoftGraph (crsGraph6 101) 1) := by
  have hneIso : ¬ Nonempty (graph6_103 ≃g graph6_104) := by
    rintro ⟨e⟩
    have hc1 : graph6_103.Adj 1 0 ∧ graph6_103.Adj 1 2 ∧ graph6_103.Adj 1 3 ∧
        graph6_103.Adj 4 2 ∧ graph6_103.Adj 4 3 ∧ graph6_103.Adj 4 5 := by decide
    have hc2 : ∀ v a b c : Fin 6, v ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
        ¬ (graph6_104.Adj v a ∧ graph6_104.Adj v b ∧ graph6_104.Adj v c) := by decide
    by_cases h1 : e 1 = 2
    · have h4 : e 4 ≠ 2 := fun h4 ↦ by
        have h41 : (4 : Fin 6) = 1 := e.injective (h4.trans h1.symm)
        simp at h41
      exact hc2 (e 4) (e 2) (e 3) (e 5) h4
        (fun h ↦ by have := e.injective h; simp at this)
        (fun h ↦ by have := e.injective h; simp at this)
        (fun h ↦ by have := e.injective h; simp at this)
        ⟨e.map_rel_iff.mpr hc1.2.2.2.1, e.map_rel_iff.mpr hc1.2.2.2.2.1,
          e.map_rel_iff.mpr hc1.2.2.2.2.2⟩
    · exact hc2 (e 1) (e 0) (e 2) (e 3) h1
        (fun h ↦ by have := e.injective h; simp at this)
        (fun h ↦ by have := e.injective h; simp at this)
        (fun h ↦ by have := e.injective h; simp at this)
        ⟨e.map_rel_iff.mpr hc1.1, e.map_rel_iff.mpr hc1.2.1, e.map_rel_iff.mpr hc1.2.2.1⟩
  have h515_2 : IsLambdaSoftGraph graph5_15 2 := by
    rw [show (2 : ℝ) = (((1 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph5_iff 14 1]
    decide
  have h661_4 : IsLambdaSoftGraph graph6_61 4 := by
    rw [show (4 : ℝ) = (((3 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph6_iff 60 3]
    decide
  have hnoK3 : IsEmpty (SimpleGraph.Copy graph5_2 graph5_22) := by
    refine ⟨fun c ↦ ?_⟩
    have h01 := c.toHom.map_rel (show graph5_2.Adj 0 1 by decide)
    have h02 := c.toHom.map_rel (show graph5_2.Adj 0 2 by decide)
    have h12 := c.toHom.map_rel (show graph5_2.Adj 1 2 by decide)
    revert h01 h02 h12
    generalize c 0 = a; generalize c 1 = b; generalize c 2 = d
    revert a b d; decide
  have h54_4 : IsLambdaSoftGraph (crsGraph5 3) 4 := by
    rw [show (4 : ℝ) = (((3 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph5_iff 3 3]
    decide
  have h6102_1 : IsLambdaSoftGraph (crsGraph6 101) 1 := by
    rw [show (1 : ℝ) = (((0 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph6_iff 101 0]
    decide
  exact ⟨⟨graph6_86_eq_graph6_87, ⟨graph6_87BIsoGraph6_91⟩, by decide, hneIso⟩,
    graph6_74_not_isLambdaGraph_two,
    ⟨graph6_92_two_eigenvector_and_not_soft.2.1, graph6_92_two_eigenvector_and_not_soft.2.2⟩,
    ⟨graph5_13_printed_fails_and_repaired.1, graph5_13_printed_fails_and_repaired.2.1⟩,
    ⟨graph6_49_printed_fails_and_repaired.1, graph6_49_printed_fails_and_repaired.2.1⟩,
    ⟨graph6_9_printed_fails_and_repaired.1, graph6_9_printed_fails_and_repaired.2.1⟩,
    ⟨h515_2, h661_4⟩, ⟨isLambdaSoftGraph_graph5_3_three_not.2, hnoK3⟩, ⟨h54_4, h6102_1⟩⟩

/-- **Appendix B `links` column misprints (`ck.tex:1945-2322`)**:
exact edge counts `(crsGraph5 k).edgeFinset.card` and `(crsGraph6 idx).edgeFinset.card` vs.
misprinted `links` column entries in Tables `tab3a`, `tab5`, `tab6b`, `tab6a`, and `tab8a`. -/
theorem appendixB_links_column_repairs :
    (crsGraph6 52).edgeFinset.card = 8 ∧
      (crsGraph5 10).edgeFinset.card = 9 ∧ (crsGraph5 12).edgeFinset.card = 8 ∧
      (crsGraph5 17).edgeFinset.card = 6 ∧ (crsGraph5 18).edgeFinset.card = 6 ∧
      (crsGraph6 8).edgeFinset.card = 12 ∧ (crsGraph6 12).edgeFinset.card = 11 ∧
      (crsGraph6 13).edgeFinset.card = 11 ∧ (crsGraph6 15).edgeFinset.card = 11 ∧
      (crsGraph6 17).edgeFinset.card = 11 ∧ (crsGraph6 30).edgeFinset.card = 10 ∧
      (crsGraph6 0).edgeFinset.card = 15 ∧ (crsGraph6 1).edgeFinset.card = 14 ∧
      (crsGraph6 2).edgeFinset.card = 13 ∧ (crsGraph6 3).edgeFinset.card = 13 :=
  ⟨(crsGraph6_connected_and_card 52).2.trans (by decide),
   (crsGraph5_connected_and_card 10).2.trans (by decide),
   (crsGraph5_connected_and_card 12).2.trans (by decide),
   (crsGraph5_connected_and_card 17).2.trans (by decide),
   (crsGraph5_connected_and_card 18).2.trans (by decide),
   (crsGraph6_connected_and_card 8).2.trans (by decide),
   (crsGraph6_connected_and_card 12).2.trans (by decide),
   (crsGraph6_connected_and_card 13).2.trans (by decide),
   (crsGraph6_connected_and_card 15).2.trans (by decide),
   (crsGraph6_connected_and_card 17).2.trans (by decide),
   (crsGraph6_connected_and_card 30).2.trans (by decide),
   (crsGraph6_connected_and_card 0).2.trans (by decide),
   (crsGraph6_connected_and_card 1).2.trans (by decide),
   (crsGraph6_connected_and_card 2).2.trans (by decide),
   (crsGraph6_connected_and_card 3).2.trans (by decide)⟩

end LandscapeAndCatalogErrata

end Papers.arxiv_2301_08369
