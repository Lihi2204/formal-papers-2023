module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathleen O'Hara, Dennis Stanton, "Notes for
   Neighborly Partitions", arXiv:2307.06786v1, https://arxiv.org/abs/2307.06786v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06786.ReducedGraph

/-!
# Proof of the Four-Term Recurrence for `GF_n(q)` (`arXiv:2307.06786`, Prop. 4.2 & §§5–6)

This module formalizes Proposition 4.2 (`\label{ourgnrecur}`) and its Section 5 proof via the six
connected component types of the reduced graph `G'_λ`, together with the two-variable vertex-edge
refinement used in Section 6 (Proposition 6.2 `\label{edgevertex}`):

1. **Shift bijection (`shiftPair`, `unshiftPair`, `main.tex:503-505`)**: shifting all parts of an
   admissible neighborly partition by `+ d` preserves part count, admissibility, edge count of
   `G'_λ`, and `sign(λ)` while shifting weight by `d * n`. For `d = 1`, `(1 - q^n) GF_n(q)` is the
   signed generating function for admissible neighborly partitions with `n` parts containing `1`.
2. **Six-case first-component decomposition (`firstCompCase`, `prependCase`, `main.tex:505-525`)**:
   partitioning `{λ ∈ admNeighborlyWithParts n N | 1 ∈ λ.mu1}` according to the six possible shapes
   of the connected component of `1` in `G'_λ` (`1 ↔ 1`, `1 ↔ 2`, `1 ↔ 1 ↔ 2`, `1 ↔ 2 ↔ 2`,
   `1 ↔ 2 ↔ 3`, `1 ↔ 2 ↔ 2 ↔ 3`) and proving the six weight-, part-, edge-, and sign-shifting
   bijections.
3. **Base cases & Proposition 4.2 (`\label{ourgnrecur}`, `gfParts_zero`, `gfParts_one`,
   `gfParts_two`, `gfParts_three`, `gfParts_ourgnrecur`)**: the four-term $q$-difference recurrence
   for `GF_n(q)` (`n ≥ 4`) and initial values for `n = 0, 1, 2, 3`.
4. **Vertex-edge generating function (`admNeighborlyWithVertexEdge`, `gfVertexEdge`,
   `gfVertexEdge_recurrence`, `main.tex:542-559`)**: the two-variable `(V, E)` generating function
   and its four-term recurrence.
-/

public section

namespace Papers.arxiv_2307_06786

open scoped BigOperators PowerSeries

/-! ## §5.5 Characterization of `runsOf` and `mu2InRun` under Shifting and Prepending -/

private theorem eq_of_runs_props {L₁ L₂ : List (ℕ × ℕ)}
    (h1a : ∀ c ∈ L₁, c.1 ≤ c.2) (h1b : L₁.Pairwise (fun c1 c2 ↦ c1.2 + 1 < c2.1))
    (h2a : ∀ c ∈ L₂, c.1 ≤ c.2) (h2b : L₂.Pairwise (fun c1 c2 ↦ c1.2 + 1 < c2.1))
    (hcov : ∀ x, (∃ c ∈ L₁, c.1 ≤ x ∧ x ≤ c.2) ↔ (∃ c ∈ L₂, c.1 ≤ x ∧ x ≤ c.2)) :
    L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs =>
      rcases (hcov b.1).mpr ⟨b, List.mem_cons_self, le_rfl, h2a b List.mem_cons_self⟩ with
        ⟨c, hc, _⟩
      exact False.elim (List.not_mem_nil hc)
  | cons a as ih =>
    cases L₂ with
    | nil =>
      rcases (hcov a.1).mp ⟨a, List.mem_cons_self, le_rfl, h1a a List.mem_cons_self⟩ with
        ⟨c, hc, _⟩
      exact False.elim (List.not_mem_nil hc)
    | cons b bs =>
      rw [List.pairwise_cons] at h1b h2b
      have ha_le : a.1 ≤ a.2 := h1a a List.mem_cons_self
      have hb_le : b.1 ≤ b.2 := h2a b List.mem_cons_self
      have hmin_a : ∀ x, (∃ c ∈ a :: as, c.1 ≤ x ∧ x ≤ c.2) → a.1 ≤ x := by
        rintro x ⟨c, hc, hcx, _⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hcx
        · have := h1b.1 c hc'; omega
      have hmin_b : ∀ x, (∃ c ∈ b :: bs, c.1 ≤ x ∧ x ≤ c.2) → b.1 ≤ x := by
        rintro x ⟨c, hc, hcx, _⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hcx
        · have := h2b.1 c hc'; omega
      have hab1 : a.1 = b.1 := le_antisymm
        (hmin_a b.1 ((hcov b.1).mpr ⟨b, List.mem_cons_self, le_rfl, hb_le⟩))
        (hmin_b a.1 ((hcov a.1).mp ⟨a, List.mem_cons_self, le_rfl, ha_le⟩))
      have hnot_a : ¬∃ c ∈ a :: as, c.1 ≤ a.2 + 1 ∧ a.2 + 1 ≤ c.2 := by
        rintro ⟨c, hc, h1, h2⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · omega
        · have := h1b.1 c hc'; omega
      have hnot_b : ¬∃ c ∈ b :: bs, c.1 ≤ b.2 + 1 ∧ b.2 + 1 ≤ c.2 := by
        rintro ⟨c, hc, h1, h2⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · omega
        · have := h2b.1 c hc'; omega
      have hab2 : a.2 = b.2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot_a ((hcov (a.2 + 1)).mpr ⟨b, List.mem_cons_self, by omega, by omega⟩)
        · exact hnot_b ((hcov (b.2 + 1)).mp ⟨a, List.mem_cons_self, by omega, by omega⟩)
      have hab : a = b := Prod.ext hab1 hab2
      subst hab
      congr 1
      refine ih (fun c hc ↦ h1a c (List.mem_cons_of_mem _ hc)) h1b.2
        (fun c hc ↦ h2a c (List.mem_cons_of_mem _ hc)) h2b.2 fun x ↦ ?_
      have htail1 : (∃ c ∈ as, c.1 ≤ x ∧ x ≤ c.2) ↔
          (∃ c ∈ a :: as, c.1 ≤ x ∧ x ≤ c.2) ∧ a.2 < x := by
        refine ⟨fun ⟨c, hc, h1, h2⟩ ↦ ⟨⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩, ?_⟩,
          fun ⟨⟨c, hc, h1, h2⟩, hgt⟩ ↦ ?_⟩
        · have := h1b.1 c hc; omega
        · rcases List.mem_cons.mp hc with rfl | hc'
          · omega
          · exact ⟨c, hc', h1, h2⟩
      have htail2 : (∃ c ∈ bs, c.1 ≤ x ∧ x ≤ c.2) ↔
          (∃ c ∈ a :: bs, c.1 ≤ x ∧ x ≤ c.2) ∧ a.2 < x := by
        refine ⟨fun ⟨c, hc, h1, h2⟩ ↦ ⟨⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩, ?_⟩,
          fun ⟨⟨c, hc, h1, h2⟩, hgt⟩ ↦ ?_⟩
        · have := h2b.1 c hc; omega
        · rcases List.mem_cons.mp hc with rfl | hc'
          · omega
          · exact ⟨c, hc', h1, h2⟩
      rw [htail1, htail2, hcov x]

private theorem eq_runsOf_of_props {mu1 : Finset ℕ} {L : List (ℕ × ℕ)}
    (h1 : ∀ c ∈ L, c.1 ≤ c.2) (h2 : L.Pairwise (fun c1 c2 ↦ c1.2 + 1 < c2.1))
    (h3 : ∀ x, (∃ c ∈ L, c.1 ≤ x ∧ x ≤ c.2) ↔ x ∈ mu1) : L = runsOf mu1 :=
  eq_of_runs_props h1 h2 (fun _ hc ↦ mem_runsOf_le hc) (runsOf_pairwise_lt mu1)
    (fun x ↦ (h3 x).trans mem_mu1_iff_exists_run)

/-- Shifting every element of a finite set `s : Finset ℕ` by `+ d`. -/
@[expose] def shiftFinset (d : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.map ⟨(· + d), add_left_injective d⟩

@[simp] theorem mem_shiftFinset {d x : ℕ} {s : Finset ℕ} :
    x ∈ shiftFinset d s ↔ d ≤ x ∧ x - d ∈ s := by
  simp only [shiftFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨by omega, by rwa [show x - d = y by omega]⟩,
    fun ⟨hle, hy⟩ ↦ ⟨x - d, hy, by omega⟩⟩

@[simp] theorem card_shiftFinset (d : ℕ) (s : Finset ℕ) :
    (shiftFinset d s).card = s.card := Finset.card_map _

private theorem sum_shiftFinset (d : ℕ) (s : Finset ℕ) :
    (∑ x ∈ shiftFinset d s, x) = (∑ x ∈ s, x) + d * s.card := by
  rw [shiftFinset, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_comm]

private theorem runsOf_shiftFinset (d : ℕ) (mu1 : Finset ℕ) :
    runsOf (shiftFinset d mu1) = (runsOf mu1).map fun c ↦ (c.1 + d, c.2 + d) := by
  symm
  refine eq_runsOf_of_props ?_ ?_ ?_
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro c hc; have := mem_runsOf_le hc; omega
  · rw [List.pairwise_map]
    exact (runsOf_pairwise_lt mu1).imp fun h ↦ by omega
  · intro x
    rw [mem_shiftFinset, mem_mu1_iff_exists_run]
    simp only [List.mem_map, Prod.exists, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, h1, h2⟩
      exact ⟨by omega, a, b, hab, by omega, by omega⟩
    · rintro ⟨hle, a, b, hab, h1, h2⟩
      exact ⟨a + d, b + d, ⟨a, b, hab, rfl, rfl⟩, by omega, by omega⟩

private theorem mu2InRun_shiftFinset (d : ℕ) (mu2 : Finset ℕ) {k n : ℕ} (hkn : k ≤ n) :
    mu2InRun (shiftFinset d mu2) (k + d) (n + d) = (mu2InRun mu2 k n).map (· + d) := by
  refine eq_of_pairwise_lt_of_mem_iff (mu2InRun_pairwise_lt _ _ _) ?_ fun x ↦ ?_
  · rw [List.pairwise_map]
    exact (mu2InRun_pairwise_lt mu2 k n).imp fun h ↦ by omega
  · rw [mem_mu2InRun (by omega), List.mem_map, mem_shiftFinset]
    refine ⟨fun ⟨⟨h1, h2⟩, hle, hm⟩ ↦ ⟨x - d, (mem_mu2InRun hkn).mpr ⟨⟨by omega, by omega⟩, hm⟩,
      by omega⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    obtain ⟨⟨h1, h2⟩, hm⟩ := (mem_mu2InRun hkn).mp hy
    exact ⟨⟨by omega, by omega⟩, by omega, by simpa using hm⟩

private theorem sigChainAux_map_add (d prev n : ℕ) (rest : List ℕ) :
    sigChainAux (prev + d) (n + d) (rest.map (· + d)) = sigChainAux prev n rest := by
  induction rest generalizing prev with
  | nil => simp [Nat.add_sub_add_right]
  | cons next rest ih =>
    simp only [List.map_cons, sigChainAux_cons, Nat.add_sub_add_right, ih]

private theorem sigChainList_map_add (d k n : ℕ) (a : List ℕ) :
    sigChainList (k + d) (n + d) (a.map (· + d)) = sigChainList k n a := by
  cases a with
  | nil => simp [Nat.add_sub_add_right]
  | cons a1 rest =>
    simp only [List.map_cons, sigChainList_cons, Nat.add_sub_add_right, sigChainAux_map_add]

/-! ## §5.6 The Shift Bijection (`shiftPair` and `unshiftPair`, `main.tex:503-505`) -/

/-- Shifting all parts of a neighborly partition `p = (μ₁, μ₂)` by `+ d` (`main.tex:503-505`). -/
@[expose] def shiftPair (d : ℕ) (p : NeighborlyPair) : NeighborlyPair where
  mu1 := shiftFinset d p.mu1
  mu2 := shiftFinset d p.mu2
  pos_mu1 x hx := by
    obtain ⟨_, hy⟩ := mem_shiftFinset.mp hx
    have := p.pos_mu1 (x - d) hy; omega
  mu2_subset x hx := by
    obtain ⟨hle, hy⟩ := mem_shiftFinset.mp hx
    exact mem_shiftFinset.mpr ⟨hle, p.mu2_subset hy⟩
  singleton_mem_mu2 x hx1 hprev hnext := by
    obtain ⟨hle, hy1⟩ := mem_shiftFinset.mp hx1
    have hpos : 1 ≤ x - d := p.pos_mu1 (x - d) hy1
    refine mem_shiftFinset.mpr ⟨hle, p.singleton_mem_mu2 (x - d) hy1 ?_ ?_⟩
    · intro hmem
      by_cases h1 : x - d = 1
      · simp [h1] at hmem
      · exact hprev (mem_shiftFinset.mpr ⟨by omega, by
          rwa [show x - 1 - d = x - d - 1 by omega]⟩)
    · intro hmem
      exact hnext (mem_shiftFinset.mpr ⟨by omega, by rwa [show x + 1 - d = x - d + 1 by omega]⟩)

/-- Unshifting all parts of a neighborly partition `p = (μ₁, μ₂)` with parts `≥ d + 1` by `- d`. -/
@[expose] def unshiftPair (d : ℕ) (p : NeighborlyPair) (h : ∀ x ∈ p.mu1, d + 1 ≤ x) :
    NeighborlyPair where
  mu1 := p.mu1.image (· - d)
  mu2 := p.mu2.image (· - d)
  pos_mu1 y hy := by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have := h x hx; omega
  mu2_subset y hy := by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨x, p.mu2_subset hx, rfl⟩
  singleton_mem_mu2 y hy1 hprev hnext := by
    rcases Finset.mem_image.mp hy1 with ⟨x, hx1, rfl⟩
    have hdx : d + 1 ≤ x := h x hx1
    refine Finset.mem_image.mpr ⟨x, p.singleton_mem_mu2 x hx1 ?_ ?_, rfl⟩
    · intro hmem
      by_cases hEq : x = d + 1
      · subst hEq
        have := h d (by simpa using hmem); omega
      · exact hprev (Finset.mem_image.mpr ⟨x - 1, hmem, by omega⟩)
    · intro hmem
      exact hnext (Finset.mem_image.mpr ⟨x + 1, hmem, by omega⟩)

theorem shiftPair_numParts (d : ℕ) (p : NeighborlyPair) :
    (shiftPair d p).numParts = p.numParts := by
  simp [NeighborlyPair.numParts_def, shiftPair]

theorem shiftPair_weight (d : ℕ) (p : NeighborlyPair) :
    (shiftPair d p).weight = p.weight + d * p.numParts := by
  simp only [NeighborlyPair.weight_def, NeighborlyPair.numParts_def, shiftPair, sum_shiftFinset]
  ring

@[simp] theorem shiftPair_sigList (d : ℕ) (p : NeighborlyPair) :
    sigList (shiftPair d p).mu1 (shiftPair d p).mu2 = sigList p.mu1 p.mu2 := by
  simp only [sigList_def, shiftPair, runsOf_shiftFinset, List.flatMap_map]
  refine List.flatMap_congr fun c hc ↦ ?_
  rw [mu2InRun_shiftFinset d p.mu2 (mem_runsOf_le hc), sigChainList_map_add]

theorem shiftPair_isAdmissible_iff (d : ℕ) (p : NeighborlyPair) :
    (shiftPair d p).IsAdmissible ↔ p.IsAdmissible := by
  simp [NeighborlyPair.isAdmissible_iff, shiftPair_sigList]

theorem shiftPair_sign (d : ℕ) (p : NeighborlyPair) :
    (shiftPair d p).sign = p.sign := by
  rw [NeighborlyPair.sign_def, NeighborlyPair.sign_def, countOneModThree_def, countOneModThree_def,
    shiftPair_sigList]
  simp [shiftPair]

theorem shiftPair_reducedGraph_edges (d : ℕ) (p : NeighborlyPair) (hp : p.IsAdmissible) :
    (reducedGraph (shiftPair d p)).edgeFinset.card = (reducedGraph p).edgeFinset.card := by
  rw [reducedGraph_edgeFinset_card (shiftPair d p) ((shiftPair_isAdmissible_iff d p).mpr hp),
    reducedGraph_edgeFinset_card p hp, shiftPair_sigList]
  simp [shiftPair]

@[simp] theorem unshiftPair_shiftPair (d : ℕ) (p : NeighborlyPair)
    (h : ∀ x ∈ (shiftPair d p).mu1, d + 1 ≤ x) :
    unshiftPair d (shiftPair d p) h = p := by
  ext x <;> simp only [unshiftPair, shiftPair, Finset.mem_image, mem_shiftFinset]
  · refine ⟨?_, fun hx ↦ ⟨x + d, ⟨by omega, by simpa using hx⟩, by omega⟩⟩
    rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
  · refine ⟨?_, fun hx ↦ ⟨x + d, ⟨by omega, by simpa using hx⟩, by omega⟩⟩
    rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy

@[simp] theorem shiftPair_unshiftPair (d : ℕ) (p : NeighborlyPair)
    (h : ∀ x ∈ p.mu1, d + 1 ≤ x) :
    shiftPair d (unshiftPair d p h) = p := by
  ext x <;> simp only [shiftPair, unshiftPair, mem_shiftFinset, Finset.mem_image]
  · refine ⟨?_, fun hx ↦ ⟨by have := h x hx; omega, x, hx, rfl⟩⟩
    rintro ⟨_, y, hy, hEq⟩
    have := h y hy
    rwa [show x = y by omega]
  · refine ⟨?_, fun hx ↦ ⟨by have := h x (p.mu2_subset hx); omega, x, hx, rfl⟩⟩
    rintro ⟨_, y, hy, hEq⟩
    have := h y (p.mu2_subset hy)
    rwa [show x = y by omega]

theorem shiftPair_injective (d : ℕ) : Function.Injective (shiftPair d) := by
  intro q₁ q₂ h
  have h1 := unshiftPair_shiftPair d q₁ fun x hx ↦ by
    obtain ⟨_, hy⟩ := mem_shiftFinset.mp hx; have := q₁.pos_mu1 _ hy; omega
  have h2 := unshiftPair_shiftPair d q₂ fun x hx ↦ by
    obtain ⟨_, hy⟩ := mem_shiftFinset.mp hx; have := q₂.pos_mu1 _ hy; omega
  rw [← h1, ← h2]; congr 1

/-! ## §5.7 The Six-Case First-Component Decomposition (`main.tex:505-525`) -/

/-- Classification of a neighborly partition `p` with `1 ∈ p.mu1` into the 6 cases of the proof of
Proposition 4.2 (`main.tex:508-522`), corresponding to the six shapes of the connected component
of `1` in `G'_p`:
- `0`: `1 ↔ 1` (`1 ∈ p.mu2 ∧ 2 ∉ p.mu1`)
- `1`: `1 ↔ 2` (`1 ∉ p.mu2 ∧ 2 ∉ p.mu2 ∧ 3 ∉ p.mu1`)
- `2`: `1 ↔ 1 ↔ 2` (`1 ∈ p.mu2 ∧ 2 ∈ p.mu1`)
- `3`: `1 ↔ 2 ↔ 2` (`1 ∉ p.mu2 ∧ 2 ∈ p.mu2 ∧ 3 ∉ p.mu1`)
- `4`: `1 ↔ 2 ↔ 3` (`1 ∉ p.mu2 ∧ 2 ∉ p.mu2 ∧ 3 ∈ p.mu1`)
- `5`: `1 ↔ 2 ↔ 2 ↔ 3` (`1 ∉ p.mu2 ∧ 2 ∈ p.mu2 ∧ 3 ∈ p.mu1`). -/
@[expose] def firstCompCase (p : NeighborlyPair) : Fin 6 :=
  if 1 ∈ p.mu2 then
    if 2 ∈ p.mu1 then 2 else 0
  else if 2 ∈ p.mu2 then
    if 3 ∈ p.mu1 then 5 else 3
  else
    if 3 ∈ p.mu1 then 4 else 1

/-- Length `r` of the backbone prefix `[1, r]` in the first component of `G'_p` for case `c`. -/
@[expose] def caseR : Fin 6 → ℕ := ![1, 2, 2, 2, 3, 3]

/-- Label shift `d` applied to remaining parts after deleting the first component for case `c`. -/
@[expose] def caseD : Fin 6 → ℕ := ![2, 3, 2, 3, 3, 3]

/-- Hanging part set `S = μ₂ ∩ [1, r]` of the first component for case `c`. -/
@[expose] def caseS : Fin 6 → Finset ℕ := ![{1}, ∅, {1}, {2}, ∅, {2}]

/-- Vertex count `Δv = r + |S|` of the first component for case `c`. -/
@[expose] def caseDv : Fin 6 → ℕ := ![2, 2, 3, 3, 3, 4]

/-- Edge count `Δe = Δv - 1` of the first component for case `c`. -/
@[expose] def caseDe : Fin 6 → ℕ := ![1, 1, 2, 2, 2, 3]

/-- Weight `w₀` of the first component for case `c` (`2, 3, 4, 5, 6, 8`). -/
@[expose] def caseW0 : Fin 6 → ℕ := ![2, 3, 4, 5, 6, 8]

/-- For an admissible neighborly partition `p` with `1 ∈ p.mu1`, `firstCompCase p` agrees with the
component shape `compOfStart p 1` of Proposition 5.4 (`\label{sixprop}`, `main.tex:489-522`). -/
theorem compOfStart_one_eq_of_firstCompCase (p : NeighborlyPair) (hp : p.IsAdmissible)
    (h1 : 1 ∈ p.mu1) :
    compOfStart p 1 =
      match firstCompCase p with
      | 0 => .hangPair 1
      | 1 => .backboneEdge 1
      | 2 => .leftHangTriple 1
      | 3 => .rightHangTriple 1
      | 4 => .backboneTriple 1
      | 5 => .midHangQuad 1 := by
  have hdel1 : isDeletedBackboneEdge p.mu1 p.mu2 1 = false := by
    rw [isDeletedBackboneEdge_def, chainEdgeIndex_def]
    have hle : leftChainDist p.mu1 p.mu2 1 ≤ 1 := by
      rw [leftChainDist_succ]; simp [p.zero_notMem_mu1]; split_ifs <;> omega
    interval_cases (leftChainDist p.mu1 p.mu2 1) <;> simp
  have hRBB1 : HasRBB p 1 ↔ 2 ∈ p.mu1 := by
    simp [hasRBB_iff, h1, hdel1]
  rw [compOfStart_def]; unfold firstCompCase
  by_cases hm1 : 1 ∈ p.mu2
  · by_cases hx2 : 2 ∈ p.mu1
    · have hnot2 : ¬HasRBB p 2 := by
        rintro ⟨_, hx3, hdel⟩
        have hnot_hm2 : 2 ∉ p.mu2 := not_mem_mu2_succ p hp hm1
        have hL1 := leftChainDist_of_mem_mu2 p.mu1 p.mu2 le_rfl hm1
        have hL2 : leftChainDist p.mu1 p.mu2 2 = 2 := by
          rw [leftChainDist_succ]; simp [hnot_hm2, h1, hL1]
        have hidx : chainEdgeIndex p.mu1 p.mu2 2 = 3 := by rw [chainEdgeIndex_def]; omega
        have hlen : 3 ≤ chainEdgeLength p.mu1 p.mu2 2 := by rw [chainEdgeLength_def]; omega
        have hmod := hp _ (chainEdgeLength_mem_sigList p hx2 hx3 hp)
        have hd3 := isDeletedChainEdgeIndex_three hmod hlen
        rw [isDeletedBackboneEdge_def, hidx, hd3] at hdel; contradiction
      have h12 : HasRBB p 1 := hRBB1.mpr hx2
      simp only [hm1, hx2, h12, hnot2, ↓reduceIte]
    · have h12 : ¬HasRBB p 1 := fun h ↦ hx2 (hRBB1.mp h)
      simp only [hm1, hx2, h12, ↓reduceIte]
  · have hx2 : 2 ∈ p.mu1 := by
      by_contra hnot
      exact hm1 (p.singleton_mem_mu2 1 h1 p.zero_notMem_mu1 hnot)
    have h12 : HasRBB p 1 := hRBB1.mpr hx2
    have hRBB2 : HasRBB p 2 ↔ 3 ∈ p.mu1 := by
      refine ⟨fun h ↦ h.2.1, fun hx3 ↦ ⟨hx2, hx3, ?_⟩⟩
      rw [isDeletedBackboneEdge_def, chainEdgeIndex_def]
      have hL2 : leftChainDist p.mu1 p.mu2 2 = 1 := by
        rw [leftChainDist_succ]; split_ifs with hm2
        · rfl
        · rw [leftChainDist_of_run_start p.mu1 p.mu2 le_rfl hm1 p.zero_notMem_mu1]
      rw [hL2]; simp
    by_cases hm2 : 2 ∈ p.mu2 <;> by_cases hx3 : 3 ∈ p.mu1
    · have h23 : HasRBB p 2 := hRBB2.mpr hx3; simp only [hm1, hm2, hx3, h12, h23, ↓reduceIte]
    · have h23 : ¬HasRBB p 2 := fun h ↦ hx3 (hRBB2.mp h)
      simp only [hm1, hm2, hx3, h12, h23, ↓reduceIte]
    · have h23 : HasRBB p 2 := hRBB2.mpr hx3; simp only [hm1, hm2, hx3, h12, h23, ↓reduceIte]
    · have h23 : ¬HasRBB p 2 := fun h ↦ hx3 (hRBB2.mp h)
      simp only [hm1, hm2, hx3, h12, h23, ↓reduceIte]

/-- Prepending the `c`-th first component `(Finset.Icc 1 (caseR c), caseS c)` to
`shiftPair (caseD c) q` (`main.tex:508-522`). -/
@[expose] def prependCase (c : Fin 6) (q : NeighborlyPair) : NeighborlyPair where
  mu1 := Finset.Icc 1 (caseR c) ∪ shiftFinset (caseD c) q.mu1
  mu2 := caseS c ∪ shiftFinset (caseD c) q.mu2
  pos_mu1 x hx := by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rw [Finset.mem_Icc] at hx1; omega
    · exact (shiftPair (caseD c) q).pos_mu1 x hx2
  mu2_subset x hx := by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · refine Finset.mem_union.mpr (Or.inl ?_)
      have hsub : caseS c ⊆ Finset.Icc 1 (caseR c) := by fin_cases c <;> decide
      exact hsub hx1
    · exact Finset.mem_union.mpr (Or.inr ((shiftPair (caseD c) q).mu2_subset hx2))
  singleton_mem_mu2 x hx1 hprev hnext := by
    rcases Finset.mem_union.mp hx1 with hxL | hxR
    · refine Finset.mem_union.mpr (Or.inl ?_)
      by_cases hc0 : c = 0
      · subst hc0
        simp only [caseR, Matrix.cons_val_zero, Finset.Icc_self, Finset.mem_singleton] at hxL
        subst hxL; decide
      · have hr : 2 ≤ caseR c := by fin_cases c <;> first | contradiction | decide
        rw [Finset.mem_Icc] at hxL
        by_cases hx_eq : x = 1
        · exact False.elim (hnext (Finset.mem_union.mpr
            (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))))
        · exact False.elim (hprev (Finset.mem_union.mpr
            (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))))
    · refine Finset.mem_union.mpr (Or.inr ?_)
      exact (shiftPair (caseD c) q).singleton_mem_mu2 x hxR
        (fun h ↦ hprev (Finset.mem_union.mpr (Or.inr h)))
        (fun h ↦ hnext (Finset.mem_union.mpr (Or.inr h)))

private theorem disjoint_Icc_shiftFinset (c : Fin 6) (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    Disjoint (Finset.Icc 1 (caseR c)) (shiftFinset (caseD c) s) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_Icc] at hx1
  obtain ⟨hle, hy⟩ := mem_shiftFinset.mp hx2
  have hpos : 0 < x - caseD c := hs (x - caseD c) hy
  have hRD : caseR c ≤ caseD c := by fin_cases c <;> decide
  omega

private theorem disjoint_caseS_shiftFinset (c : Fin 6) (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    Disjoint (caseS c) (shiftFinset (caseD c) s) := by
  refine Disjoint.mono_left ?_ (disjoint_Icc_shiftFinset c s hs)
  fin_cases c <;> decide

theorem prependCase_injective (c : Fin 6) : Function.Injective (prependCase c) := by
  intro q₁ q₂ h
  have h1 : (prependCase c q₁).mu1 \ Finset.Icc 1 (caseR c) =
      (prependCase c q₂).mu1 \ Finset.Icc 1 (caseR c) := by rw [h]
  have h2 : (prependCase c q₁).mu2 \ Finset.Icc 1 (caseR c) =
      (prependCase c q₂).mu2 \ Finset.Icc 1 (caseR c) := by rw [h]
  have hsubS : caseS c ⊆ Finset.Icc 1 (caseR c) := by fin_cases c <;> decide
  have h1' : shiftFinset (caseD c) q₁.mu1 = shiftFinset (caseD c) q₂.mu1 := by
    have ha := Finset.union_sdiff_cancel_left (disjoint_Icc_shiftFinset c q₁.mu1 q₁.pos_mu1)
    have hb := Finset.union_sdiff_cancel_left (disjoint_Icc_shiftFinset c q₂.mu1 q₂.pos_mu1)
    rwa [prependCase, ha, prependCase, hb] at h1
  have h2' : shiftFinset (caseD c) q₁.mu2 = shiftFinset (caseD c) q₂.mu2 := by
    have hd1 := disjoint_Icc_shiftFinset c q₁.mu2 fun _ hx ↦ q₁.pos_mu2 hx
    have hd2 := disjoint_Icc_shiftFinset c q₂.mu2 fun _ hx ↦ q₂.pos_mu2 hx
    have ha : (caseS c ∪ shiftFinset (caseD c) q₁.mu2) \ Finset.Icc 1 (caseR c) =
        shiftFinset (caseD c) q₁.mu2 := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hsubS,
        Finset.empty_union, hd1.sdiff_eq_right]
    have hb : (caseS c ∪ shiftFinset (caseD c) q₂.mu2) \ Finset.Icc 1 (caseR c) =
        shiftFinset (caseD c) q₂.mu2 := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hsubS,
        Finset.empty_union, hd2.sdiff_eq_right]
    rwa [prependCase, ha, prependCase, hb] at h2
  ext x
  · have := Finset.ext_iff.mp h1' (x + caseD c)
    simpa [mem_shiftFinset] using this
  · have := Finset.ext_iff.mp h2' (x + caseD c)
    simpa [mem_shiftFinset] using this

@[simp] theorem one_mem_prependCase_mu1 (c : Fin 6) (q : NeighborlyPair) :
    1 ∈ (prependCase c q).mu1 := by
  refine Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩))
  fin_cases c <;> decide

@[simp] theorem firstCompCase_prependCase (c : Fin 6) (q : NeighborlyPair) :
    firstCompCase (prependCase c q) = c := by
  fin_cases c <;> simp [firstCompCase, prependCase, caseR, caseD, caseS, q.zero_notMem_mu1]

theorem prependCase_numParts (c : Fin 6) (q : NeighborlyPair) :
    (prependCase c q).numParts = q.numParts + caseDv c := by
  rw [NeighborlyPair.numParts_def, prependCase,
    Finset.card_union_of_disjoint (disjoint_Icc_shiftFinset c q.mu1 q.pos_mu1),
    Finset.card_union_of_disjoint (disjoint_caseS_shiftFinset c q.mu2 fun _ ↦ q.pos_mu2),
    card_shiftFinset, card_shiftFinset, NeighborlyPair.numParts_def]
  have hdv : (Finset.Icc 1 (caseR c)).card + (caseS c).card = caseDv c := by
    fin_cases c <;> decide
  omega

theorem prependCase_weight (c : Fin 6) (q : NeighborlyPair) :
    (prependCase c q).weight = q.weight + caseW0 c + caseD c * q.numParts := by
  rw [NeighborlyPair.weight_def, prependCase,
    Finset.sum_union (disjoint_Icc_shiftFinset c q.mu1 q.pos_mu1),
    Finset.sum_union (disjoint_caseS_shiftFinset c q.mu2 fun _ ↦ q.pos_mu2),
    sum_shiftFinset, sum_shiftFinset, NeighborlyPair.weight_def, NeighborlyPair.numParts_def]
  have hw0 : (∑ x ∈ Finset.Icc 1 (caseR c), x) + (∑ x ∈ caseS c, x) = caseW0 c := by
    fin_cases c <;> decide
  linarith

private theorem runsOf_prepend_gap (r : ℕ) (hr : 1 ≤ r) (mu1' : Finset ℕ)
    (hgt : ∀ x ∈ mu1', r + 1 < x) :
    runsOf (Finset.Icc 1 r ∪ mu1') = (1, r) :: runsOf mu1' := by
  symm
  refine eq_runsOf_of_props ?_ ?_ ?_
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hr
    · exact mem_runsOf_le hc'
  · rw [List.pairwise_cons]
    refine ⟨fun c hc ↦ ?_, runsOf_pairwise_lt mu1'⟩
    exact hgt c.1 (mem_runsOf_mem_mu1 hc le_rfl (mem_runsOf_le hc))
  · intro x
    simp only [List.mem_cons, exists_eq_or_imp, Finset.mem_union, Finset.mem_Icc,
      mem_mu1_iff_exists_run]

private theorem runsOf_prepend_glue (r n : ℕ) (hr : 1 ≤ r) (hkn : r + 1 ≤ n)
    (mu1' : Finset ℕ) (rest : List (ℕ × ℕ))
    (hruns : runsOf mu1' = (r + 1, n) :: rest) :
    runsOf (Finset.Icc 1 r ∪ mu1') = (1, n) :: rest := by
  symm
  have hle_all : ∀ c ∈ (r + 1, n) :: rest, c.1 ≤ c.2 :=
    fun c hc ↦ mem_runsOf_le (mu1 := mu1') (hruns.symm ▸ hc)
  have hpair : ((r + 1, n) :: rest).Pairwise (fun c1 c2 ↦ c1.2 + 1 < c2.1) :=
    hruns ▸ runsOf_pairwise_lt mu1'
  rw [List.pairwise_cons] at hpair
  refine eq_runsOf_of_props ?_ ?_ ?_
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · exact hle_all c (List.mem_cons_of_mem _ hc')
  · rw [List.pairwise_cons]
    exact ⟨fun c hc ↦ hpair.1 c hc, hpair.2⟩
  · intro x
    rw [Finset.mem_union, Finset.mem_Icc, mem_mu1_iff_exists_run, hruns]
    simp only [List.mem_cons, exists_eq_or_imp]
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | hrest)
      · by_cases hxr : x ≤ r
        · exact Or.inl ⟨h1, hxr⟩
        · exact Or.inr (Or.inl ⟨by omega, h2⟩)
      · exact Or.inr (Or.inr hrest)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | hrest)
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr hrest

private theorem mu2InRun_union_left (S mu2' : Finset ℕ) {r : ℕ} (hr : 1 ≤ r)
    (hgt : ∀ x ∈ mu2', r < x) :
    mu2InRun (S ∪ mu2') 1 r = mu2InRun S 1 r := by
  refine eq_of_pairwise_lt_of_mem_iff (mu2InRun_pairwise_lt _ _ _) (mu2InRun_pairwise_lt _ _ _)
    fun x ↦ ?_
  rw [mem_mu2InRun hr, mem_mu2InRun hr, Finset.mem_union]
  exact ⟨fun ⟨h, hx⟩ ↦ ⟨h, hx.elim id fun h' ↦ False.elim (by have := hgt x h'; omega)⟩,
    fun ⟨h, hx⟩ ↦ ⟨h, Or.inl hx⟩⟩

private theorem mu2InRun_union_right (S mu2' : Finset ℕ) {r k n : ℕ}
    (hS : ∀ x ∈ S, x ≤ r) (hrk : r < k) (hkn : k ≤ n) :
    mu2InRun (S ∪ mu2') k n = mu2InRun mu2' k n := by
  refine eq_of_pairwise_lt_of_mem_iff (mu2InRun_pairwise_lt _ _ _) (mu2InRun_pairwise_lt _ _ _)
    fun x ↦ ?_
  rw [mem_mu2InRun hkn, mem_mu2InRun hkn, Finset.mem_union]
  exact ⟨fun ⟨h, hx⟩ ↦ ⟨h, hx.elim (fun h' ↦ False.elim (by have := hS x h'; omega)) id⟩,
    fun ⟨h, hx⟩ ↦ ⟨h, Or.inr hx⟩⟩

private theorem mu2InRun_union_glue (S mu2' : Finset ℕ) {r n : ℕ}
    (hr : 1 ≤ r) (hrn : r + 1 ≤ n) (hS : ∀ x ∈ S, x ≤ r) (hgt : ∀ x ∈ mu2', r < x) :
    mu2InRun (S ∪ mu2') 1 n = mu2InRun S 1 r ++ mu2InRun mu2' (r + 1) n := by
  refine eq_of_pairwise_lt_of_mem_iff (mu2InRun_pairwise_lt _ _ _) ?_ fun x ↦ ?_
  · rw [List.pairwise_append]
    refine ⟨mu2InRun_pairwise_lt _ _ _, mu2InRun_pairwise_lt _ _ _, fun a ha b hb ↦ ?_⟩
    rw [mem_mu2InRun hr] at ha
    rw [mem_mu2InRun hrn] at hb
    omega
  · rw [mem_mu2InRun (by omega), List.mem_append, mem_mu2InRun hr, mem_mu2InRun hrn,
      Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h1, h2⟩, hxS | hxM⟩
      · exact Or.inl ⟨⟨h1, hS x hxS⟩, hxS⟩
      · exact Or.inr ⟨⟨hgt x hxM, h2⟩, hxM⟩
    · rintro (⟨⟨h1, h2⟩, hxS⟩ | ⟨⟨h1, h2⟩, hxM⟩)
      · exact ⟨⟨h1, by omega⟩, Or.inl hxS⟩
      · exact ⟨⟨by omega, h2⟩, Or.inr hxM⟩

private theorem runsOf_cons_of_one_mem {mu1 : Finset ℕ} (hpos : ∀ x ∈ mu1, 0 < x)
    (h1 : 1 ∈ mu1) :
    ∃ (n : ℕ) (rest : List (ℕ × ℕ)), 1 ≤ n ∧ runsOf mu1 = (1, n) :: rest := by
  obtain ⟨⟨c1, c2⟩, hc, hc1, hc2⟩ := mem_mu1_iff_exists_run.mp h1
  have hc_pos : 1 ≤ c1 := hpos c1 (mem_runsOf_mem_mu1 hc le_rfl (mem_runsOf_le hc))
  have hpair := runsOf_pairwise_lt mu1
  cases h : runsOf mu1 with
  | nil => simp [h] at hc
  | cons a rest =>
    rw [h, List.pairwise_cons] at hpair
    rcases List.mem_cons.mp (h ▸ hc) with rfl | hc'
    · exact ⟨c2, rest, by omega, congrArg (· :: rest) (Prod.ext (by omega) rfl)⟩
    · have := hpair.1 (c1, c2) hc'; dsimp at hc1 hc2 this; omega

private theorem sigChainList_glue_eq {c : Fin 6}
    (hc : c = 2 ∨ c = 4 ∨ c = 5) {n : ℕ} (hn1 : 1 ≤ n)
    {a : List ℕ} (ha_pos : ∀ x ∈ a, 1 ≤ x) :
    ∃ (h : ℕ) (t : List ℕ),
      sigChainList 1 n a = h :: t ∧
      sigChainList 1 (n + caseR c)
        (mu2InRun (caseS c) 1 (caseR c) ++ a.map (· + caseR c)) =
        (if c = 2 then [1] else if c = 5 then [2] else []) ++ ((h + 3) :: t) := by
  cases ha : a with
  | nil =>
    refine ⟨n - 1, [], by rfl, ?_⟩
    rcases hc with rfl | rfl | rfl
    · have hm : mu2InRun (caseS 2) 1 (caseR 2) = [1] := by decide
      have heq : n + 2 - 1 + 1 = n - 1 + 3 := by omega
      rw [hm]; change [1, n + 2 - 1 + 1] = [1, n - 1 + 3]; rw [heq]
    · have hm : mu2InRun (caseS 4) 1 (caseR 4) = [] := by decide
      have heq : n + 3 - 1 = n - 1 + 3 := by omega
      rw [hm]; change [n + 3 - 1] = [n - 1 + 3]; rw [heq]
    · have hm : mu2InRun (caseS 5) 1 (caseR 5) = [2] := by decide
      have heq : n + 3 - 2 + 1 = n - 1 + 3 := by omega
      rw [hm]; change [2, n + 3 - 2 + 1] = [2, n - 1 + 3]; rw [heq]
  | cons a1 as =>
    have ha1 : 1 ≤ a1 := ha_pos a1 (ha ▸ List.mem_cons_self)
    refine ⟨a1, sigChainAux a1 n as, ?_, ?_⟩
    · have heq : a1 - 1 + 1 = a1 := by omega
      change (a1 - 1 + 1) :: sigChainAux a1 n as = a1 :: sigChainAux a1 n as
      rw [heq]
    · rcases hc with rfl | rfl | rfl
      · have hm : mu2InRun (caseS 2) 1 (caseR 2) = [1] := by decide
        have heq : a1 + 2 - 1 + 2 = a1 + 3 := by omega
        rw [hm]
        change 1 :: (a1 + 2 - 1 + 2) :: sigChainAux (a1 + 2) (n + 2) (as.map (· + 2)) =
          1 :: (a1 + 3) :: sigChainAux a1 n as
        rw [sigChainAux_map_add 2 a1 n as, heq]
      · have hm : mu2InRun (caseS 4) 1 (caseR 4) = [] := by decide
        have heq : a1 + 3 - 1 + 1 = a1 + 3 := by omega
        rw [hm]
        change (a1 + 3 - 1 + 1) :: sigChainAux (a1 + 3) (n + 3) (as.map (· + 3)) =
          (a1 + 3) :: sigChainAux a1 n as
        rw [sigChainAux_map_add 3 a1 n as, heq]
      · have hm : mu2InRun (caseS 5) 1 (caseR 5) = [2] := by decide
        have heq : a1 + 3 - 2 + 2 = a1 + 3 := by omega
        rw [hm]
        change 2 :: (a1 + 3 - 2 + 2) :: sigChainAux (a1 + 3) (n + 3) (as.map (· + 3)) =
          2 :: (a1 + 3) :: sigChainAux a1 n as
        rw [sigChainAux_map_add 3 a1 n as, heq]

private theorem sigChainList_glue_props {c : Fin 6}
    (hc : c = 2 ∨ c = 4 ∨ c = 5) {n : ℕ} (hn1 : 1 ≤ n)
    {a : List ℕ} (ha_pos : ∀ x ∈ a, 1 ≤ x)
    (tailRuns : List ℕ) :
    let L_new := sigChainList 1 (n + caseR c)
      (mu2InRun (caseS c) 1 (caseR c) ++ a.map (· + caseR c)) ++ tailRuns
    let L_old := sigChainList 1 n a ++ tailRuns
    ((∀ L ∈ L_new, L % 3 ≠ 0) ↔ (∀ L ∈ L_old, L % 3 ≠ 0)) ∧
    (L_new.map (fun L ↦ L - L / 3)).sum =
      (L_old.map (fun L ↦ L - L / 3)).sum + caseDe c + (caseS c).card := by
  intro L_new L_old
  obtain ⟨h, t, hold, hnew⟩ := sigChainList_glue_eq hc hn1 ha_pos
  dsimp [L_new, L_old]
  rw [hold, hnew]
  have hmod : (h + 3) % 3 = h % 3 := Nat.add_mod_right h 3
  have hdiv : (h + 3) - (h + 3) / 3 = (h - h / 3) + 2 := by omega
  rcases hc with rfl | rfl | rfl
  · have hcd : caseDe 2 = 2 ∧ (caseS 2).card = 1 := by decide
    rw [hcd.1, hcd.2]
    change ((∀ L ∈ 1 :: (h + 3) :: (t ++ tailRuns), L % 3 ≠ 0) ↔
        (∀ L ∈ h :: (t ++ tailRuns), L % 3 ≠ 0)) ∧
      ((1 :: (h + 3) :: (t ++ tailRuns)).map (fun L ↦ L - L / 3)).sum =
        ((h :: (t ++ tailRuns)).map (fun L ↦ L - L / 3)).sum + 2 + 1
    simp only [List.mem_cons, forall_eq_or_imp, hmod, List.map_cons, List.sum_cons, hdiv]
    refine ⟨⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨by decide, h1⟩⟩, ?_⟩
    dsimp; generalize h - h / 3 = x; omega
  · have hcd : caseDe 4 = 2 ∧ (caseS 4).card = 0 := by decide
    rw [hcd.1, hcd.2]
    change ((∀ L ∈ (h + 3) :: (t ++ tailRuns), L % 3 ≠ 0) ↔
        (∀ L ∈ h :: (t ++ tailRuns), L % 3 ≠ 0)) ∧
      (((h + 3) :: (t ++ tailRuns)).map (fun L ↦ L - L / 3)).sum =
        ((h :: (t ++ tailRuns)).map (fun L ↦ L - L / 3)).sum + 2 + 0
    simp only [List.mem_cons, forall_eq_or_imp, hmod, List.map_cons, List.sum_cons, hdiv]
    refine ⟨by tauto, ?_⟩
    dsimp; generalize h - h / 3 = x; omega
  · have hcd : caseDe 5 = 3 ∧ (caseS 5).card = 1 := by decide
    rw [hcd.1, hcd.2]
    change ((∀ L ∈ 2 :: (h + 3) :: (t ++ tailRuns), L % 3 ≠ 0) ↔
        (∀ L ∈ h :: (t ++ tailRuns), L % 3 ≠ 0)) ∧
      ((2 :: (h + 3) :: (t ++ tailRuns)).map (fun L ↦ L - L / 3)).sum =
        ((h :: (t ++ tailRuns)).map (fun L ↦ L - L / 3)).sum + 3 + 1
    simp only [List.mem_cons, forall_eq_or_imp, hmod, List.map_cons, List.sum_cons, hdiv]
    refine ⟨⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨by decide, h1⟩⟩, ?_⟩
    dsimp; generalize h - h / 3 = x; omega

private theorem sigList_prependCase_props (c : Fin 6) (q : NeighborlyPair) :
    ((prependCase c q).IsAdmissible ↔ q.IsAdmissible) ∧
    ((sigList (prependCase c q).mu1 (prependCase c q).mu2).map (fun L ↦ L - L / 3)).sum =
      ((sigList q.mu1 q.mu2).map (fun L ↦ L - L / 3)).sum + caseDe c + (caseS c).card := by
  have hr : 1 ≤ caseR c := by fin_cases c <;> decide
  have hRD : caseR c ≤ caseD c := by fin_cases c <;> decide
  have hS_le : ∀ x ∈ caseS c, x ≤ caseR c := by fin_cases c <;> decide
  have hM_gt : ∀ x ∈ shiftFinset (caseD c) q.mu2, caseR c < x := by
    intro x hx; obtain ⟨hle, hy⟩ := mem_shiftFinset.mp hx
    have hpos := q.pos_mu2 hy; omega
  by_cases hglue : caseR c = caseD c ∧ 1 ∈ q.mu1
  · rcases hglue with ⟨hrd, h1q⟩
    obtain ⟨n, rest, hn1, hruns_q⟩ := runsOf_cons_of_one_mem q.pos_mu1 h1q
    have hruns_shift : runsOf (shiftFinset (caseD c) q.mu1) =
        (caseR c + 1, n + caseR c) :: rest.map (fun p ↦ (p.1 + caseR c, p.2 + caseR c)) := by
      rw [← hrd, runsOf_shiftFinset, hruns_q, List.map_cons, Nat.add_comm 1 (caseR c)]
    have hruns_p : runsOf (prependCase c q).mu1 =
        (1, n + caseR c) :: rest.map (fun p ↦ (p.1 + caseR c, p.2 + caseR c)) :=
      runsOf_prepend_glue (caseR c) (n + caseR c) hr (by omega)
        (shiftFinset (caseD c) q.mu1) _ hruns_shift
    have hrest_eq : (rest.map (fun p ↦ (p.1 + caseR c, p.2 + caseR c))).flatMap
        (fun p ↦ sigChainList p.1 p.2 (mu2InRun (prependCase c q).mu2 p.1 p.2)) =
        rest.flatMap (fun p ↦ sigChainList p.1 p.2 (mu2InRun q.mu2 p.1 p.2)) := by
      rw [List.flatMap_map]
      refine List.flatMap_congr fun p hp ↦ ?_
      have hpair : ((1, n) :: rest).Pairwise (fun c1 c2 ↦ c1.2 + 1 < c2.1) :=
        hruns_q ▸ runsOf_pairwise_lt q.mu1
      rw [List.pairwise_cons] at hpair
      have hgt_p : 1 < p.1 := by have := hpair.1 p hp; omega
      have hle_p : p.1 ≤ p.2 := mem_runsOf_le (hruns_q.symm ▸ List.mem_cons_of_mem _ hp)
      rw [prependCase, mu2InRun_union_right (caseS c) (shiftFinset (caseD c) q.mu2)
        hS_le (by omega) (by omega),
        ← hrd, mu2InRun_shiftFinset (caseR c) q.mu2 hle_p, sigChainList_map_add]
    have hmu2_first : mu2InRun (prependCase c q).mu2 1 (n + caseR c) =
        mu2InRun (caseS c) 1 (caseR c) ++ (mu2InRun q.mu2 1 n).map (· + caseR c) := by
      rw [prependCase, mu2InRun_union_glue (caseS c) (shiftFinset (caseD c) q.mu2)
        hr (by omega) hS_le hM_gt,
        ← hrd, ← mu2InRun_shiftFinset (caseR c) q.mu2 hn1, Nat.add_comm 1 (caseR c)]
    have hsig_p : sigList (prependCase c q).mu1 (prependCase c q).mu2 =
        sigChainList 1 (n + caseR c)
          (mu2InRun (caseS c) 1 (caseR c) ++ (mu2InRun q.mu2 1 n).map (· + caseR c)) ++
          rest.flatMap (fun p ↦ sigChainList p.1 p.2 (mu2InRun q.mu2 p.1 p.2)) := by
      rw [sigList_def, hruns_p, List.flatMap_cons, hmu2_first, hrest_eq]
    have hsig_q : sigList q.mu1 q.mu2 =
        sigChainList 1 n (mu2InRun q.mu2 1 n) ++
          rest.flatMap (fun p ↦ sigChainList p.1 p.2 (mu2InRun q.mu2 p.1 p.2)) := by
      rw [sigList_def, hruns_q, List.flatMap_cons]
    have hc_cases : c = 2 ∨ c = 4 ∨ c = 5 := by fin_cases c <;> revert hrd <;> decide
    have ha_pos : ∀ x ∈ mu2InRun q.mu2 1 n, 1 ≤ x :=
      fun x hx ↦ ((mem_mu2InRun hn1).mp hx).1.1
    rw [NeighborlyPair.isAdmissible_iff, NeighborlyPair.isAdmissible_iff, hsig_p, hsig_q]
    exact sigChainList_glue_props hc_cases hn1 ha_pos _
  · have hgt_mu1 : ∀ x ∈ shiftFinset (caseD c) q.mu1, caseR c + 1 < x := by
      intro x hx
      obtain ⟨hle, hy⟩ := mem_shiftFinset.mp hx
      have hpos := q.pos_mu1 (x - caseD c) hy
      by_cases hrd : caseR c = caseD c
      · have hne1 : x - caseD c ≠ 1 := fun h1 ↦ hglue ⟨hrd, h1 ▸ hy⟩
        omega
      · omega
    have hruns_p : runsOf (prependCase c q).mu1 =
        (1, caseR c) :: (runsOf q.mu1).map (fun p ↦ (p.1 + caseD c, p.2 + caseD c)) := by
      rw [prependCase, runsOf_prepend_gap (caseR c) hr _ hgt_mu1, runsOf_shiftFinset]
    have hsig_p : sigList (prependCase c q).mu1 (prependCase c q).mu2 =
        sigChainList 1 (caseR c) (mu2InRun (caseS c) 1 (caseR c)) ++ sigList q.mu1 q.mu2 := by
      rw [sigList_def, hruns_p, List.flatMap_cons,
        prependCase, mu2InRun_union_left (caseS c) (shiftFinset (caseD c) q.mu2) hr hM_gt,
        List.flatMap_map]
      congr 1
      rw [sigList_def]
      refine List.flatMap_congr fun p hp ↦ ?_
      have hp_pos : 1 ≤ p.1 := q.pos_mu1 p.1 (mem_runsOf_mem_mu1 hp le_rfl (mem_runsOf_le hp))
      rw [mu2InRun_union_right (caseS c) (shiftFinset (caseD c) q.mu2) hS_le (by omega)
        (by have := mem_runsOf_le hp; omega),
        mu2InRun_shiftFinset (caseD c) q.mu2 (mem_runsOf_le hp), sigChainList_map_add]
    have hinit_adm : ∀ L ∈ sigChainList 1 (caseR c) (mu2InRun (caseS c) 1 (caseR c)),
        L % 3 ≠ 0 := by fin_cases c <;> decide
    have hinit_sum :
        ((sigChainList 1 (caseR c) (mu2InRun (caseS c) 1 (caseR c))).map (fun L ↦ L - L / 3)).sum =
        caseDe c + (caseS c).card := by fin_cases c <;> decide
    rw [NeighborlyPair.isAdmissible_iff, NeighborlyPair.isAdmissible_iff, hsig_p]
    refine ⟨⟨fun h L hL ↦ h L (List.mem_append.mpr (Or.inr hL)),
      fun h L hL ↦ (List.mem_append.mp hL).elim (hinit_adm L) (h L)⟩, ?_⟩
    rw [List.map_append, List.sum_append, hinit_sum]; omega

theorem prependCase_isAdmissible_iff (c : Fin 6) (q : NeighborlyPair) :
    (prependCase c q).IsAdmissible ↔ q.IsAdmissible :=
  (sigList_prependCase_props c q).1

theorem prependCase_reducedGraph_edges (c : Fin 6) (q : NeighborlyPair) (hq : q.IsAdmissible) :
    (reducedGraph (prependCase c q)).edgeFinset.card =
      (reducedGraph q).edgeFinset.card + caseDe c := by
  have hp : (prependCase c q).IsAdmissible := (prependCase_isAdmissible_iff c q).mpr hq
  have hsum := (sigList_prependCase_props c q).2
  have hsum_q := reducedGraph_edgeFinset_card_add_mu2_card q hq
  have hmu2 : (prependCase c q).mu2.card = (caseS c).card + q.mu2.card := by
    rw [prependCase,
      Finset.card_union_of_disjoint (disjoint_caseS_shiftFinset c q.mu2 fun _ ↦ q.pos_mu2),
      card_shiftFinset]
  rw [reducedGraph_edgeFinset_card (prependCase c q) hp, hsum, hmu2]
  omega

theorem prependCase_sign (c : Fin 6) (q : NeighborlyPair) (hq : q.IsAdmissible) :
    (prependCase c q).sign = (-1 : ℤ) ^ (caseDe c) * q.sign := by
  have hp : (prependCase c q).IsAdmissible := (prependCase_isAdmissible_iff c q).mpr hq
  rw [sign_eq_neg_one_pow_reducedGraph_edges (prependCase c q) hp,
    sign_eq_neg_one_pow_reducedGraph_edges q hq,
    prependCase_reducedGraph_edges c q hq, pow_add, mul_comm]

/-- Every admissible neighborly partition `p` containing `1` is in the image of
`prependCase (firstCompCase p)` (`main.tex:505-525`). -/
theorem exists_prependCase_of_firstCompCase (p : NeighborlyPair)
    (hp : p.IsAdmissible) (h1 : 1 ∈ p.mu1) :
    ∃ q : NeighborlyPair, prependCase (firstCompCase p) q = p := by
  have hno3 : ∀ x ∈ p.mu1, x + 1 ∈ p.mu1 →
      chainEdgeLength p.mu1 p.mu2 x ≠ 3 := fun x hx1 hx2 h3 ↦
    hp 3 (h3 ▸ chainEdgeLength_mem_sigList p hx1 hx2 hp) rfl
  have hx2_of_not_hm1 : 1 ∉ p.mu2 → 2 ∈ p.mu1 := fun hm1 ↦ by
    by_contra hx2; exact hm1 (p.singleton_mem_mu2 1 h1 p.zero_notMem_mu1 hx2)
  have hnot_hm3 : 1 ∉ p.mu2 → 2 ∉ p.mu2 → 3 ∈ p.mu1 → 3 ∉ p.mu2 :=
    fun hm1 hm2 hx3 hm3 ↦ by
      have hx2 := hx2_of_not_hm1 hm1
      have hL1 := leftChainDist_of_run_start p.mu1 p.mu2 le_rfl hm1 p.zero_notMem_mu1
      have hL2 : leftChainDist p.mu1 p.mu2 2 = 1 := by
        rw [leftChainDist_succ]; simp [hm2, h1, hL1]
      have hR3 := rightChainDist_of_mem_mu2 p.mu1 p.mu2 hm3
      exact hno3 2 hx2 hx3 (by rw [chainEdgeLength_def, hL2, hR3])
  have hprops :
      Finset.Icc 1 (caseR (firstCompCase p)) ⊆ p.mu1 ∧
      p.mu2 ∩ Finset.Icc 1 (caseR (firstCompCase p)) = caseS (firstCompCase p) ∧
      (caseD (firstCompCase p) ∉ p.mu1 ∨
        (caseD (firstCompCase p) = caseR (firstCompCase p) ∧
          leftChainDist p.mu1 p.mu2 (caseR (firstCompCase p)) = 2)) := by
    unfold firstCompCase
    have hIcc2 : 2 ∈ p.mu1 → Finset.Icc 1 2 ⊆ p.mu1 := fun hx2 x hx ↦ by
      rw [Finset.mem_Icc] at hx; rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl <;> assumption
    have hIcc3 : 2 ∈ p.mu1 → 3 ∈ p.mu1 → Finset.Icc 1 3 ⊆ p.mu1 := fun hx2 hx3 x hx ↦ by
      rw [Finset.mem_Icc] at hx
      rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl <;> assumption
    by_cases hm1 : 1 ∈ p.mu2
    · have hnot_hm2 : 2 ∉ p.mu2 := not_mem_mu2_succ p hp hm1
      by_cases hx2 : 2 ∈ p.mu1
      · simp only [hm1, hx2, ↓reduceIte]; dsimp [caseR, caseD, caseS]
        refine ⟨hIcc2 hx2, ?_, Or.inr ⟨rfl, ?_⟩⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
          exact ⟨fun ⟨hmx, _⟩ ↦ by
            rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl; exacts [rfl, (hnot_hm2 hmx).elim],
            fun hEq ↦ ⟨hEq ▸ hm1, by omega, by omega⟩⟩
        · have hL1 := leftChainDist_of_mem_mu2 p.mu1 p.mu2 le_rfl hm1
          rw [leftChainDist_succ]; simp [hnot_hm2, h1, hL1]
      · simp only [hm1, hx2, ↓reduceIte]; dsimp [caseR, caseD, caseS]
        refine ⟨by simpa using h1, ?_, Or.inl hx2⟩
        ext x; simp only [Finset.Icc_self, Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hm1, h⟩⟩
    · have hx2 := hx2_of_not_hm1 hm1
      by_cases hm2 : 2 ∈ p.mu2
      · have hnot_hm3' : 3 ∉ p.mu2 := not_mem_mu2_succ p hp hm2
        by_cases hx3 : 3 ∈ p.mu1
        · simp only [hm1, hm2, hx3, ↓reduceIte]; dsimp [caseR, caseD, caseS]
          refine ⟨hIcc3 hx2 hx3, ?_, Or.inr ⟨rfl, ?_⟩⟩
          · ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
            exact ⟨fun ⟨hmx, _⟩ ↦ by
              rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl
              exacts [(hm1 hmx).elim, rfl, (hnot_hm3' hmx).elim],
              fun hEq ↦ ⟨hEq ▸ hm2, by omega, by omega⟩⟩
          · have hL2 := leftChainDist_of_mem_mu2 p.mu1 p.mu2 (by omega) hm2
            rw [leftChainDist_succ]; simp [hnot_hm3', hx2, hL2]
        · simp only [hm1, hm2, hx3, ↓reduceIte]; dsimp [caseR, caseD, caseS]
          refine ⟨hIcc2 hx2, ?_, Or.inl hx3⟩
          ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
          exact ⟨fun ⟨hmx, _⟩ ↦ by
            rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl; exacts [(hm1 hmx).elim, rfl],
            fun hEq ↦ ⟨hEq ▸ hm2, by omega, by omega⟩⟩
      · by_cases hx3 : 3 ∈ p.mu1
        · have hm3 : 3 ∉ p.mu2 := hnot_hm3 hm1 hm2 hx3
          simp only [hm1, hm2, hx3, ↓reduceIte]; dsimp [caseR, caseD, caseS]
          refine ⟨hIcc3 hx2 hx3, ?_, Or.inr ⟨rfl, ?_⟩⟩
          · ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
            rintro ⟨hmx, h1x, hx3'⟩
            rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl <;> contradiction
          · have hL1 := leftChainDist_of_run_start p.mu1 p.mu2 le_rfl hm1 p.zero_notMem_mu1
            have hL2 : leftChainDist p.mu1 p.mu2 2 = 1 := by
              rw [leftChainDist_succ]; simp [hm2, h1, hL1]
            rw [leftChainDist_succ]; simp [hm3, hx2, hL2]
        · simp only [hm1, hm2, hx3, ↓reduceIte]; dsimp [caseR, caseD, caseS]
          refine ⟨hIcc2 hx2, ?_, Or.inl hx3⟩
          ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨hmx, h1x, hx2'⟩
          rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl <;> contradiction
  generalize firstCompCase p = c at hprops ⊢
  obtain ⟨hIcc_sub, hmu2_inter, hboundary⟩ := hprops
  have hRD : caseR c ≤ caseD c ∧ caseD c ≤ caseR c + 1 := by fin_cases c <;> decide
  have hr1 : 1 ≤ caseR c := by fin_cases c <;> decide
  let rem1 := p.mu1 \ Finset.Icc 1 (caseR c)
  let rem2 := p.mu2 \ Finset.Icc 1 (caseR c)
  have hrem1_ge : ∀ x ∈ rem1, caseD c + 1 ≤ x := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hx
    have := p.pos_mu1 x hx.1
    rcases hboundary with hnot_d | ⟨hrd, _⟩
    · have hne : x ≠ caseD c := fun h ↦ hnot_d (h ▸ hx.1)
      omega
    · omega
  let q : NeighborlyPair :=
    { mu1 := rem1.image (· - caseD c)
      mu2 := rem2.image (· - caseD c)
      pos_mu1 := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have := hrem1_ge x hx; omega
      mu2_subset := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rw [Finset.mem_sdiff] at hx
        exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨p.mu2_subset hx.1, hx.2⟩, rfl⟩
      singleton_mem_mu2 := fun y hy1 hprev hnext ↦ by
        rcases Finset.mem_image.mp hy1 with ⟨x, hx1, rfl⟩
        have hdx : caseD c + 1 ≤ x := hrem1_ge x hx1
        rw [Finset.mem_sdiff] at hx1
        have hx_next : x + 1 ∉ p.mu1 := fun hmem ↦
          hnext (Finset.mem_image.mpr ⟨x + 1,
            Finset.mem_sdiff.mpr ⟨hmem, by rw [Finset.mem_Icc]; omega⟩, by omega⟩)
        refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨?_, hx1.2⟩, rfl⟩
        by_cases hEq : x = caseD c + 1
        · rcases hboundary with hnot_d | ⟨hrd, hL_r⟩
          · exact p.singleton_mem_mu2 x hx1.1 (by simpa [hEq] using hnot_d) hx_next
          · by_contra hnot2
            have hr_in : caseR c ∈ p.mu1 := hIcc_sub (Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩)
            have hEq' : x = caseR c + 1 := by omega
            have hR0 : rightChainDist p.mu1 p.mu2 (caseR c + 1) = 0 :=
              rightChainDist_of_run_end p.mu1 p.mu2 (hEq' ▸ hnot2) (hEq' ▸ hx_next)
            exact hno3 (caseR c) hr_in (hEq' ▸ hx1.1) (by rw [chainEdgeLength_def, hL_r, hR0])
        · refine p.singleton_mem_mu2 x hx1.1 (fun hmem ↦ hprev ?_) hx_next
          exact Finset.mem_image.mpr ⟨x - 1,
            Finset.mem_sdiff.mpr ⟨hmem, by rw [Finset.mem_Icc]; omega⟩, by omega⟩ }
  refine ⟨q, ?_⟩
  have hshift1 : shiftFinset (caseD c) q.mu1 = rem1 := by
    ext x; simp only [q, mem_shiftFinset, Finset.mem_image]
    refine ⟨?_, fun hx ↦ ⟨by have := hrem1_ge x hx; omega, x, hx, rfl⟩⟩
    rintro ⟨_, z, hz, _⟩
    have := hrem1_ge z hz
    rwa [show x = z by omega]
  have hshift2 : shiftFinset (caseD c) q.mu2 = rem2 := by
    ext x; simp only [q, mem_shiftFinset, Finset.mem_image]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨_, z, hz, _⟩
      have hz' := Finset.mem_sdiff.mp hz
      have := hrem1_ge z (Finset.mem_sdiff.mpr ⟨p.mu2_subset hz'.1, hz'.2⟩)
      rwa [show x = z by omega]
    · have hx' := Finset.mem_sdiff.mp hx
      have := hrem1_ge x (Finset.mem_sdiff.mpr ⟨p.mu2_subset hx'.1, hx'.2⟩)
      exact ⟨by omega, x, hx, rfl⟩
  ext x
  · change x ∈ Finset.Icc 1 (caseR c) ∪ shiftFinset (caseD c) q.mu1 ↔ x ∈ p.mu1
    rw [hshift1, Finset.union_sdiff_of_subset hIcc_sub]
  · change x ∈ caseS c ∪ shiftFinset (caseD c) q.mu2 ↔ x ∈ p.mu2
    rw [hshift2, ← hmu2_inter]
    simp only [rem2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

/-! ## §5.8 Two-Variable Vertex-Edge Generating Function and Unified Recurrence Proof -/

/-- The finite set of all admissible neighborly partitions `p` of weight `N` with `V` vertices
(`p.numParts = V`) and `E` edges in the reduced graph `G'_p` (`main.tex:545-559`). -/
@[expose] def admNeighborlyWithVertexEdge (V E N : ℕ) : Finset NeighborlyPair :=
  (admNeighborlyWithParts V N).filter fun p ↦ (reducedGraph p).edgeFinset.card = E

@[simp] theorem mem_admNeighborlyWithVertexEdge {V E N : ℕ} {p : NeighborlyPair} :
    p ∈ admNeighborlyWithVertexEdge V E N ↔
      p.numParts = V ∧ p.weight = N ∧ p.IsAdmissible ∧
      (reducedGraph p).edgeFinset.card = E := by
  rw [admNeighborlyWithVertexEdge, Finset.mem_filter, mem_admNeighborlyWithParts]
  tauto

/-- **Two-variable vertex-edge generating function (`Proposition 6.2, main.tex:545-559`)**
for signed admissible neighborly partitions `p` such that `G'_p` has `V` vertices and `E` edges. -/
def gfVertexEdge (R : Type*) [CommRing R] (V E : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun N ↦ ∑ p ∈ admNeighborlyWithVertexEdge V E N, (p.sign : R)

/-- Definitional formula for `gfVertexEdge`. -/
theorem gfVertexEdge_def (R : Type*) [CommRing R] (V E : ℕ) :
    gfVertexEdge R V E =
      PowerSeries.mk fun N ↦ ∑ p ∈ admNeighborlyWithVertexEdge V E N, (p.sign : R) := by
  rfl

/-- Coefficient extraction for `gfVertexEdge`. -/
@[simp] theorem coeff_gfVertexEdge (R : Type*) [CommRing R] (V E N : ℕ) :
    PowerSeries.coeff N (gfVertexEdge R V E) =
      ∑ p ∈ admNeighborlyWithVertexEdge V E N, (p.sign : R) :=
  PowerSeries.coeff_mk N _

private theorem admNeighborlyWithParts_zero (N : ℕ) :
    admNeighborlyWithParts 0 N = if N = 0 then {NeighborlyPair.empty} else ∅ := by
  ext p
  simp only [mem_admNeighborlyWithParts, NeighborlyPair.numParts_def]
  split_ifs with hN
  · subst hN
    simp only [Finset.mem_singleton]
    refine ⟨fun ⟨h1, _, _⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hm1 : p.mu1 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hm2 : p.mu2 = ∅ := Finset.card_eq_zero.mp (by omega)
    ext x <;> simp [hm1, hm2]
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro h1 hw _
    have hm1 : p.mu1 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hm2 : p.mu2 = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [NeighborlyPair.weight_def, hm1, hm2] at hw
    simp at hw; omega

/-- **Base case `n = 0` (`main.tex:372-375`)**: `GF_0(q) = 1`. -/
@[simp] theorem gfParts_zero (R : Type*) [CommRing R] : gfParts R 0 = 1 := by
  ext N
  rw [coeff_gfParts, admNeighborlyWithParts_zero]
  have hcount : countOneModThree ∅ ∅ = 0 := by decide
  split_ifs with hN <;> simp [hN, hcount]

/-- **Base case `V = 0` for `gfVertexEdge`**: `gfVertexEdge R 0 E = if E = 0 then 1 else 0`. -/
@[simp] theorem gfVertexEdge_zero (R : Type*) [CommRing R] (E : ℕ) :
    gfVertexEdge R 0 E = if E = 0 then 1 else 0 := by
  ext N
  rw [coeff_gfVertexEdge, admNeighborlyWithVertexEdge, admNeighborlyWithParts_zero]
  have hempty : (reducedGraph NeighborlyPair.empty).edgeFinset.card = 0 := by decide
  have hcount : countOneModThree ∅ ∅ = 0 := by decide
  split_ifs with hN hE hE
  · subst hN hE; simp [Finset.filter_singleton, hempty, hcount]
  · subst hN; simp [Finset.filter_singleton, hempty, Ne.symm hE]
  · simp [hN]
  · simp

/-- Admissible neighborly partitions with `V` parts, weight `N`, and no part of size `1` are the
`shiftPair 1` image of `admNeighborlyWithParts V (N - V)` (`main.tex:503, 533`). -/
theorem filter_no_one_admParts (V N : ℕ) :
    (admNeighborlyWithParts V N).filter (fun p ↦ 1 ∉ p.mu1) =
      if V ≤ N then (admNeighborlyWithParts V (N - V)).image (shiftPair 1) else ∅ := by
  ext p
  simp only [Finset.mem_filter, mem_admNeighborlyWithParts]
  split_ifs with hVN
  · simp only [Finset.mem_image, mem_admNeighborlyWithParts]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hnum, hw, hadm⟩, hnot1⟩
      have hge2 : ∀ x ∈ p.mu1, 2 ≤ x := fun x hx ↦ by
        have := p.pos_mu1 x hx; by_contra hlt; exact hnot1 ((by omega : x = 1) ▸ hx)
      have hsu := shiftPair_unshiftPair 1 p hge2
      have hnum' : (unshiftPair 1 p hge2).numParts = V := by
        have := congrArg NeighborlyPair.numParts hsu
        rwa [shiftPair_numParts, hnum] at this
      have hw' : (unshiftPair 1 p hge2).weight = N - V := by
        have := congrArg NeighborlyPair.weight hsu
        rw [shiftPair_weight, hnum', hw] at this; omega
      have hadm' : (unshiftPair 1 p hge2).IsAdmissible :=
        (shiftPair_isAdmissible_iff 1 (unshiftPair 1 p hge2)).mp (hsu.symm ▸ hadm)
      exact ⟨unshiftPair 1 p hge2, ⟨hnum', hw', hadm'⟩, hsu⟩
    · rintro ⟨q, ⟨hnum, hw, hadm⟩, rfl⟩
      refine ⟨⟨by rw [shiftPair_numParts, hnum],
        by rw [shiftPair_weight, hw, hnum]; omega,
        (shiftPair_isAdmissible_iff 1 q).mpr hadm⟩, ?_⟩
      simp [shiftPair, q.zero_notMem_mu1]
  · simp only [Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hnum, hw, _⟩ hnot1
    have hge2 : ∀ x ∈ p.mu1, 2 ≤ x := fun x hx ↦ by
      have := p.pos_mu1 x hx; by_contra hlt; exact hnot1 ((by omega : x = 1) ▸ hx)
    have hsu := shiftPair_unshiftPair 1 p hge2
    have hnum' : (unshiftPair 1 p hge2).numParts = V := by
      have := congrArg NeighborlyPair.numParts hsu
      rwa [shiftPair_numParts, hnum] at this
    have hw' := congrArg NeighborlyPair.weight hsu
    rw [shiftPair_weight, hnum', hw] at hw'; omega

private theorem filter_case_admParts (V N : ℕ) (c : Fin 6) :
    (admNeighborlyWithParts V N).filter (fun p ↦ 1 ∈ p.mu1 ∧ firstCompCase p = c) =
      if caseDv c ≤ V ∧ caseW0 c + caseD c * (V - caseDv c) ≤ N then
        (admNeighborlyWithParts (V - caseDv c)
          (N - (caseW0 c + caseD c * (V - caseDv c)))).image (prependCase c)
      else ∅ := by
  set W := caseW0 c + caseD c * (V - caseDv c)
  ext p
  simp only [Finset.mem_filter, mem_admNeighborlyWithParts]
  split_ifs with hVW
  · simp only [Finset.mem_image, mem_admNeighborlyWithParts]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hnum, hw, hadm⟩, h1, hcase⟩
      obtain ⟨q, hqp⟩ := exists_prependCase_of_firstCompCase p hadm h1
      rw [hcase] at hqp; subst hqp
      have hq_adm : q.IsAdmissible := (prependCase_isAdmissible_iff c q).mp hadm
      have hq_num : q.numParts = V - caseDv c := by
        rw [prependCase_numParts] at hnum; omega
      have hq_w : q.weight = N - W := by
        rw [prependCase_weight, hq_num] at hw; dsimp [W]; omega
      exact ⟨q, ⟨hq_num, hq_w, hq_adm⟩, rfl⟩
    · rintro ⟨q, ⟨hq_num, hq_w, hq_adm⟩, rfl⟩
      refine ⟨⟨by rw [prependCase_numParts, hq_num]; omega,
        by rw [prependCase_weight, hq_w, hq_num]; dsimp [W]; omega,
        (prependCase_isAdmissible_iff c q).mpr hq_adm⟩,
        one_mem_prependCase_mu1 c q, firstCompCase_prependCase c q⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hnum, hw, hadm⟩ h1 hcase
    obtain ⟨q, hqp⟩ := exists_prependCase_of_firstCompCase p hadm h1
    rw [hcase] at hqp; subst hqp
    rw [prependCase_numParts] at hnum
    rw [prependCase_weight] at hw
    have hq_num : q.numParts = V - caseDv c := by omega
    rw [hq_num] at hw
    dsimp [W] at hVW; omega

private noncomputable def caseSeriesVE (R : Type*) [CommRing R] (V E : ℕ) (c : Fin 6) : R⟦X⟧ :=
  if caseDv c ≤ V ∧ caseDe c ≤ E then
    (-1 : R⟦X⟧) ^ (caseDe c) *
      (PowerSeries.X : R⟦X⟧) ^ (caseW0 c + caseD c * (V - caseDv c)) *
      gfVertexEdge R (V - caseDv c) (E - caseDe c)
  else 0

private noncomputable def caseSeriesParts (R : Type*) [CommRing R] (V : ℕ) (c : Fin 6) : R⟦X⟧ :=
  if caseDv c ≤ V then
    (-1 : R⟦X⟧) ^ (caseDe c) *
      (PowerSeries.X : R⟦X⟧) ^ (caseW0 c + caseD c * (V - caseDv c)) *
      gfParts R (V - caseDv c)
  else 0

private theorem coeff_neg_one_pow_mul_X_pow_mul (R : Type*) [CommRing R]
    (e w N : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff N ((-1 : R⟦X⟧) ^ e * (PowerSeries.X : R⟦X⟧) ^ w * f) =
      (-1 : R) ^ e * if w ≤ N then PowerSeries.coeff (N - w) f else 0 := by
  have hC : (-1 : R⟦X⟧) ^ e = PowerSeries.C ((-1 : R) ^ e) := by simp
  rw [mul_assoc, hC, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

private theorem sum_filter_firstCompCase {R : Type*} [AddCommMonoid R]
    (s : Finset NeighborlyPair) (f : NeighborlyPair → R) :
    (∑ p ∈ s.filter (fun p ↦ 1 ∈ p.mu1), f p) =
      ∑ c : Fin 6, ∑ p ∈ s.filter (fun p ↦ 1 ∈ p.mu1 ∧ firstCompCase p = c), f p := by
  have hpart : s.filter (fun p ↦ 1 ∈ p.mu1) =
      Finset.univ.biUnion fun c : Fin 6 ↦
        s.filter (fun p ↦ 1 ∈ p.mu1 ∧ firstCompCase p = c) := by
    ext p; simp
  conv_lhs => rw [hpart]
  refine Finset.sum_biUnion fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
  simp only [Finset.mem_filter] at hp1 hp2
  exact hne (hp1.2.2.symm.trans hp2.2.2)

/-- **Two-variable `(V, E)` recurrence (`Proposition 6.2, main.tex:542-559`)**:
For all `V ≥ 1` and `E ≥ 0`, `gfVertexEdge R V E` satisfies the four-term vertex-edge recurrence. -/
theorem gfVertexEdge_recurrence (R : Type*) [CommRing R] (V E : ℕ) (_hV : 1 ≤ V) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ V) * gfVertexEdge R V E =
      (if 2 ≤ V ∧ 1 ≤ E then
        -((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
          gfVertexEdge R (V - 2) (E - 1) else 0) +
      (if 3 ≤ V ∧ 2 ≤ E then
        ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
          (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
          gfVertexEdge R (V - 3) (E - 2) else 0) -
      (if 4 ≤ V ∧ 3 ≤ E then
        (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) * gfVertexEdge R (V - 4) (E - 3) else 0) := by
  have hsum : (1 - (PowerSeries.X : R⟦X⟧) ^ V) * gfVertexEdge R V E =
      ∑ c : Fin 6, caseSeriesVE R V E c := by
    ext N
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_gfVertexEdge,
      ← Finset.sum_filter_add_sum_filter_not (admNeighborlyWithVertexEdge V E N)
        (fun p ↦ 1 ∈ p.mu1)]
    have hno1 :
        (∑ p ∈ (admNeighborlyWithVertexEdge V E N).filter (fun p ↦ 1 ∉ p.mu1), (p.sign : R)) =
        if V ≤ N then PowerSeries.coeff (N - V) (gfVertexEdge R V E) else 0 := by
      rw [admNeighborlyWithVertexEdge, Finset.filter_comm, filter_no_one_admParts]
      split_ifs with hVN
      · rw [coeff_gfVertexEdge, Finset.filter_image,
          Finset.sum_image fun _ _ _ _ h ↦ shiftPair_injective 1 h]
        refine Finset.sum_congr ?_ fun q _ ↦ by rw [shiftPair_sign]
        ext q
        simp only [Finset.mem_filter, mem_admNeighborlyWithParts, mem_admNeighborlyWithVertexEdge]
        exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦
          ⟨h1, h2, h3, by rwa [shiftPair_reducedGraph_edges 1 q h3] at h4⟩,
          fun ⟨h1, h2, h3, h4⟩ ↦
            ⟨⟨h1, h2, h3⟩, by rwa [shiftPair_reducedGraph_edges 1 q h3]⟩⟩
      · simp
    rw [hno1, add_sub_cancel_right,
      sum_filter_firstCompCase (admNeighborlyWithVertexEdge V E N), map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    unfold caseSeriesVE
    set W := caseW0 c + caseD c * (V - caseDv c)
    rw [admNeighborlyWithVertexEdge, Finset.filter_comm, filter_case_admParts]
    by_cases hVE : caseDv c ≤ V ∧ caseDe c ≤ E
    · simp only [hVE, true_and, ↓reduceIte, coeff_neg_one_pow_mul_X_pow_mul]
      split_ifs with hWN
      · rw [coeff_gfVertexEdge, Finset.filter_image,
          Finset.sum_image fun _ _ _ _ h ↦ prependCase_injective c h, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun q hq ↦ ?_
        · ext q
          simp only [Finset.mem_filter, mem_admNeighborlyWithParts,
            mem_admNeighborlyWithVertexEdge]
          refine ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, ?_⟩,
            fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩⟩
          · rw [prependCase_reducedGraph_edges c q h3] at h4; omega
          · rw [prependCase_reducedGraph_edges c q h3, h4]; omega
        · have hq_adm := (mem_admNeighborlyWithVertexEdge.mp hq).2.2.1
          rw [prependCase_sign c q hq_adm]; push_cast; rfl
      · simp
    · simp only [hVE, ↓reduceIte, map_zero]
      split_ifs with hVW
      · rw [Finset.filter_image]
        refine Finset.sum_eq_zero fun p hp ↦ False.elim ?_
        simp only [Finset.mem_image, Finset.mem_filter, mem_admNeighborlyWithParts] at hp
        rcases hp with ⟨q, ⟨⟨_, _, hq_adm⟩, hedges⟩, _⟩
        rw [prependCase_reducedGraph_edges c q hq_adm] at hedges
        exact hVE ⟨hVW.1, by omega⟩
      · simp
  have h1 : caseSeriesVE R V E 0 + caseSeriesVE R V E 1 =
      (if 2 ≤ V ∧ 1 ≤ E then
        -((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
          gfVertexEdge R (V - 2) (E - 1) else 0) := by
    change (if 2 ≤ V ∧ 1 ≤ E then
        (-1 : R⟦X⟧) ^ 1 * (PowerSeries.X : R⟦X⟧) ^ (2 + 2 * (V - 2)) *
          gfVertexEdge R (V - 2) (E - 1) else 0) +
      (if 2 ≤ V ∧ 1 ≤ E then
        (-1 : R⟦X⟧) ^ 1 * (PowerSeries.X : R⟦X⟧) ^ (3 + 3 * (V - 2)) *
          gfVertexEdge R (V - 2) (E - 1) else 0) = _
    split_ifs with h
    · rw [show 2 + 2 * (V - 2) = 2 * V - 2 by omega,
        show 3 + 3 * (V - 2) = 3 * V - 3 by omega]; ring
    · simp
  have h2 : caseSeriesVE R V E 2 + caseSeriesVE R V E 3 + caseSeriesVE R V E 4 =
      (if 3 ≤ V ∧ 2 ≤ E then
        ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
          (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
          gfVertexEdge R (V - 3) (E - 2) else 0) := by
    change (if 3 ≤ V ∧ 2 ≤ E then
        (-1 : R⟦X⟧) ^ 2 * (PowerSeries.X : R⟦X⟧) ^ (4 + 2 * (V - 3)) *
          gfVertexEdge R (V - 3) (E - 2) else 0) +
      (if 3 ≤ V ∧ 2 ≤ E then
        (-1 : R⟦X⟧) ^ 2 * (PowerSeries.X : R⟦X⟧) ^ (5 + 3 * (V - 3)) *
          gfVertexEdge R (V - 3) (E - 2) else 0) +
      (if 3 ≤ V ∧ 2 ≤ E then
        (-1 : R⟦X⟧) ^ 2 * (PowerSeries.X : R⟦X⟧) ^ (6 + 3 * (V - 3)) *
          gfVertexEdge R (V - 3) (E - 2) else 0) = _
    split_ifs with h
    · rw [show 4 + 2 * (V - 3) = 2 * V - 2 by omega,
        show 5 + 3 * (V - 3) = 3 * V - 4 by omega,
        show 6 + 3 * (V - 3) = 3 * V - 3 by omega]; ring
    · simp
  have h3 : caseSeriesVE R V E 5 =
      -(if 4 ≤ V ∧ 3 ≤ E then
        (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) * gfVertexEdge R (V - 4) (E - 3) else 0) := by
    change (if 4 ≤ V ∧ 3 ≤ E then
        (-1 : R⟦X⟧) ^ 3 * (PowerSeries.X : R⟦X⟧) ^ (8 + 3 * (V - 4)) *
          gfVertexEdge R (V - 4) (E - 3) else 0) = _
    split_ifs with h
    · rw [show 8 + 3 * (V - 4) = 3 * V - 4 by omega]; ring
    · simp
  rw [hsum, Fin.sum_univ_six,
    show ∀ a b c d e f : R⟦X⟧, a + b + c + d + e + f = (a + b) + (c + d + e) + f by intros; ring,
    h1, h2, h3, ← sub_eq_add_neg]

private theorem one_sub_X_pow_mul_gfParts_eq (R : Type*) [CommRing R] {V : ℕ} (_hV : 1 ≤ V) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ V) * gfParts R V =
      (if 2 ≤ V then
        -((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
          gfParts R (V - 2) else 0) +
      (if 3 ≤ V then
        ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
          (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
          gfParts R (V - 3) else 0) -
      (if 4 ≤ V then
        (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) * gfParts R (V - 4) else 0) := by
  have hsum : (1 - (PowerSeries.X : R⟦X⟧) ^ V) * gfParts R V =
      ∑ c : Fin 6, caseSeriesParts R V c := by
    ext N
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_gfParts,
      ← Finset.sum_filter_add_sum_filter_not (admNeighborlyWithParts V N) (fun p ↦ 1 ∈ p.mu1),
      filter_no_one_admParts]
    have hno1 :
        (∑ p ∈ if V ≤ N then (admNeighborlyWithParts V (N - V)).image (shiftPair 1) else ∅,
          (p.sign : R)) =
        if V ≤ N then PowerSeries.coeff (N - V) (gfParts R V) else 0 := by
      split_ifs with hVN
      · rw [coeff_gfParts, Finset.sum_image fun _ _ _ _ h ↦ shiftPair_injective 1 h]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [shiftPair_sign]
      · simp
    rw [hno1, add_sub_cancel_right,
      sum_filter_firstCompCase (admNeighborlyWithParts V N), map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    unfold caseSeriesParts
    rw [filter_case_admParts]
    by_cases hVc : caseDv c ≤ V
    · simp only [hVc, true_and, ↓reduceIte, coeff_neg_one_pow_mul_X_pow_mul]
      split_ifs with hWN
      · rw [coeff_gfParts, Finset.sum_image fun _ _ _ _ h ↦ prependCase_injective c h,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [prependCase_sign c q (mem_admNeighborlyWithParts.mp hq).2.2]; push_cast; rfl
      · simp
    · simp [hVc]
  have h1 : caseSeriesParts R V 0 + caseSeriesParts R V 1 =
      (if 2 ≤ V then
        -((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
          gfParts R (V - 2) else 0) := by
    change (if 2 ≤ V then
        (-1 : R⟦X⟧) ^ 1 * (PowerSeries.X : R⟦X⟧) ^ (2 + 2 * (V - 2)) *
          gfParts R (V - 2) else 0) +
      (if 2 ≤ V then
        (-1 : R⟦X⟧) ^ 1 * (PowerSeries.X : R⟦X⟧) ^ (3 + 3 * (V - 2)) *
          gfParts R (V - 2) else 0) = _
    split_ifs with h
    · rw [show 2 + 2 * (V - 2) = 2 * V - 2 by omega,
        show 3 + 3 * (V - 2) = 3 * V - 3 by omega]; ring
    · simp
  have h2 : caseSeriesParts R V 2 + caseSeriesParts R V 3 + caseSeriesParts R V 4 =
      (if 3 ≤ V then
        ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
          (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
          gfParts R (V - 3) else 0) := by
    change (if 3 ≤ V then
        (-1 : R⟦X⟧) ^ 2 * (PowerSeries.X : R⟦X⟧) ^ (4 + 2 * (V - 3)) *
          gfParts R (V - 3) else 0) +
      (if 3 ≤ V then
        (-1 : R⟦X⟧) ^ 2 * (PowerSeries.X : R⟦X⟧) ^ (5 + 3 * (V - 3)) *
          gfParts R (V - 3) else 0) +
      (if 3 ≤ V then
        (-1 : R⟦X⟧) ^ 2 * (PowerSeries.X : R⟦X⟧) ^ (6 + 3 * (V - 3)) *
          gfParts R (V - 3) else 0) = _
    split_ifs with h
    · rw [show 4 + 2 * (V - 3) = 2 * V - 2 by omega,
        show 5 + 3 * (V - 3) = 3 * V - 4 by omega,
        show 6 + 3 * (V - 3) = 3 * V - 3 by omega]; ring
    · simp
  have h3 : caseSeriesParts R V 5 =
      -(if 4 ≤ V then
        (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) * gfParts R (V - 4) else 0) := by
    change (if 4 ≤ V then
        (-1 : R⟦X⟧) ^ 3 * (PowerSeries.X : R⟦X⟧) ^ (8 + 3 * (V - 4)) *
          gfParts R (V - 4) else 0) = _
    split_ifs with h
    · rw [show 8 + 3 * (V - 4) = 3 * V - 4 by omega]; ring
    · simp
  rw [hsum, Fin.sum_univ_six,
    show ∀ a b c d e f : R⟦X⟧, a + b + c + d + e + f = (a + b) + (c + d + e) + f by intros; ring,
    h1, h2, h3, ← sub_eq_add_neg]

private theorem isUnit_one_sub_X (R : Type*) [CommRing R] :
    IsUnit (1 - (PowerSeries.X : R⟦X⟧)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero]
  exact isUnit_one

/-- **Base case `n = 1` (`main.tex:372-375`)**: `GF_1(q) = 0`. -/
@[simp] theorem gfParts_one (R : Type*) [CommRing R] : gfParts R 1 = 0 := by
  refine (isUnit_one_sub_X R).mul_left_cancel ?_
  have h := one_sub_X_pow_mul_gfParts_eq R (V := 1) le_rfl
  simpa using h

/-- **Base case `n = 2` (`main.tex:373, 509-512`)**:
`(1 - q^2) GF_2(q) = -(q^2 + q^3)`. -/
theorem gfParts_two (R : Type*) [CommRing R] :
    (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * gfParts R 2 =
      -((PowerSeries.X : R⟦X⟧) ^ 2 + (PowerSeries.X : R⟦X⟧) ^ 3) := by
  have h := one_sub_X_pow_mul_gfParts_eq R (V := 2) (by omega)
  simpa using h

/-- **Base case `n = 3` (`main.tex:373, 513-519`)**:
`(1 - q^3) GF_3(q) = q^4 + q^5 + q^6`. -/
theorem gfParts_three (R : Type*) [CommRing R] :
    (1 - (PowerSeries.X : R⟦X⟧) ^ 3) * gfParts R 3 =
      (PowerSeries.X : R⟦X⟧) ^ 4 + (PowerSeries.X : R⟦X⟧) ^ 5 + (PowerSeries.X : R⟦X⟧) ^ 6 := by
  have h := one_sub_X_pow_mul_gfParts_eq R (V := 3) (by omega)
  simpa using h

/-- **Proposition 4.2 (`\label{ourgnrecur}`, `main.tex:378-386`)**:
For all `n ≥ 4`, `GF_n(q)` satisfies the four-term $q$-difference recurrence
$$(1 - q^n) GF_n(q) = -(q^{2n-2} + q^{3n-3}) GF_{n-2}(q)
  + (q^{2n-2} + q^{3n-4} + q^{3n-3}) GF_{n-3}(q) - q^{3n-4} GF_{n-4}(q).$$ -/
theorem gfParts_ourgnrecur (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ n) * gfParts R n =
      -((PowerSeries.X : R⟦X⟧) ^ (2 * n - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * n - 3)) *
        gfParts R (n - 2) +
      ((PowerSeries.X : R⟦X⟧) ^ (2 * n - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * n - 4) +
        (PowerSeries.X : R⟦X⟧) ^ (3 * n - 3)) * gfParts R (n - 3) -
      (PowerSeries.X : R⟦X⟧) ^ (3 * n - 4) * gfParts R (n - 4) := by
  have h := one_sub_X_pow_mul_gfParts_eq R (V := n) (by omega)
  simpa [show 2 ≤ n by omega, show 3 ≤ n by omega, hn] using h

/-- **Base case `V = 1` for `gfVertexEdge`**: `gfVertexEdge R 1 E = 0`. -/
@[simp] theorem gfVertexEdge_one (R : Type*) [CommRing R] (E : ℕ) :
    gfVertexEdge R 1 E = 0 := by
  refine (isUnit_one_sub_X R).mul_left_cancel ?_
  have h := gfVertexEdge_recurrence R 1 E le_rfl
  simpa using h

/-- **Base case `V = 2` for `gfVertexEdge`**:
`(1 - q^2) gfVertexEdge R 2 E = if E = 1 then -(q^2 + q^3) else 0`. -/
theorem gfVertexEdge_two (R : Type*) [CommRing R] (E : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * gfVertexEdge R 2 E =
      if E = 1 then -((PowerSeries.X : R⟦X⟧) ^ 2 + (PowerSeries.X : R⟦X⟧) ^ 3) else 0 := by
  rw [gfVertexEdge_recurrence R 2 E (by omega)]
  split_ifs <;> simp [gfVertexEdge_zero] <;> omega

/-- **Base case `V = 3` for `gfVertexEdge`**:
`(1 - q^3) gfVertexEdge R 3 E = if E = 2 then q^4 + q^5 + q^6 else 0`. -/
theorem gfVertexEdge_three (R : Type*) [CommRing R] (E : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ 3) * gfVertexEdge R 3 E =
      if E = 2 then
        (PowerSeries.X : R⟦X⟧) ^ 4 + (PowerSeries.X : R⟦X⟧) ^ 5 + (PowerSeries.X : R⟦X⟧) ^ 6
      else 0 := by
  rw [gfVertexEdge_recurrence R 3 E (by omega)]
  split_ifs <;> simp [gfVertexEdge_zero, gfVertexEdge_one] <;> omega

end Papers.arxiv_2307_06786

end
