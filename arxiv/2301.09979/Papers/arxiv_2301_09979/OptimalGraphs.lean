module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "General
   sharp upper bounds on the total coalition number", arXiv:2301.09979,
   https://arxiv.org/abs/2301.09979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2301_09979.StarDecomposition

/-!
# Characterization of Optimal Total Coalition Graphs

Formalizes the structural uniqueness theorems for optimal total coalition graphs when the
quadratic upper bound is attained: $\Delta(G) \ge 6$ even, $\Delta(G) \ge 5$ odd with fixed
matching number, and the small maximum degree cases $\Delta(G) = 1, 2, 4$ and
$(\Delta(G), \nu) = (3, 2)$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09979.totalCoalitionGraph_iso_of_even_ge_six` and
  `Papers.arxiv_2301_09979.totalCoalitionGraph_unique_of_even_ge_six`: uniqueness up to
  isomorphism for $\Delta(G) \ge 6$ even.
- `Papers.arxiv_2301_09979.maxMatchingSize_of_odd_optimal`,
  `Papers.arxiv_2301_09979.totalCoalitionGraph_iso_of_odd_ge_five_eq_left`,
  `Papers.arxiv_2301_09979.totalCoalitionGraph_iso_of_odd_ge_five_eq_right`, and
  `Papers.arxiv_2301_09979.totalCoalitionGraph_unique_of_odd_ge_five`: structure and
  uniqueness for $\Delta(G) \ge 5$ odd.
- `Papers.arxiv_2301_09979.totalCoalitionGraph_iso_of_maxDegree_eq_one`,
  `Papers.arxiv_2301_09979.totalCoalitionGraph_cases_of_maxDegree_eq_two`,
  `Papers.arxiv_2301_09979.totalCoalitionGraph_iso_of_maxDegree_eq_four`,
  `Papers.arxiv_2301_09979.maxMatchingSize_eq_two_or_three_of_maxDegree_eq_three`, and
  `Papers.arxiv_2301_09979.totalCoalitionGraph_iso_of_maxDegree_eq_three_matching_two`:
  optimal total coalition graph characterizations for $\Delta(G) \le 4$.

## Source correspondence

Corresponds to Section 4 and Section 5
($\Delta(G) = 1, 2, 4$ and $\Delta(G) = 3, \nu = 2$ at lines 342–359) of `arXiv:2301.09979`.

## Formalization Notes

See `README.md#formalization-notes` for proof-detail notes regarding the $\Delta = 5, \nu = 4$
two-leaf case and the vertex choice in the center-clique argument.
-/

public section

namespace Papers.arxiv_2301_09979

open SimpleGraph

section UniquenessTheorems

variable {V : Type*}

/-- For $\Delta(G) \ge 6$ even with $TC(G) = (\Delta(G) + 2)^2 / 4$, every optimal total coalition
graph $TCG(G, \Psi)$ is isomorphic to `starCliqueGraph ((Δ + 2) / 2) (Δ / 2)`. -/
theorem totalCoalitionGraph_iso_of_even_ge_six [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) (heven : Even G.maxDegree)
    (hΔ : 6 ≤ G.maxDegree) (hTC : totalCoalitionNumber G = (G.maxDegree + 2) ^ 2 / 4)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P) :
    Nonempty (totalCoalitionGraph G P ≃g
      starCliqueGraph ((G.maxDegree + 2) / 2) (G.maxDegree / 2)) := by
  obtain ⟨r, hr⟩ := heven
  have hΔ_eq : G.maxDegree = 2 * r := by omega
  have hr3 : 3 ≤ r := by omega
  have hcard : P.parts.card = (r + 1) ^ 2 := by
    rw [hP.2, hTC, hΔ_eq]
    have h4 : (2 * r + 2) ^ 2 = 4 * (r + 1) ^ 2 := by ring
    omega
  let m := (totalCoalitionGraph G P).maxMatchingSize
  have hm_le : m ≤ 2 * r := hΔ_eq ▸ totalCoalitionGraph_maxMatchingSize_le P
  have hm_prod : (r + 1) ^ 2 ≤ m * (2 * r - m + 2) := by
    have := card_parts_le_maxMatchingSize_mul hG hP.1
    rw [hcard, hΔ_eq] at this
    exact this
  have hm_eq : m = r + 1 := by
    have h4 : 4 * (r + 1) ^ 2 ≤ 4 * (m * (2 * r - m + 2)) := by omega
    rcases le_total m (r + 1) with hle | hge
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
      have hsq : 4 * (m * (2 * r - m + 2)) + c ^ 2 = 4 * (r + 1) ^ 2 := by
        have hsub : 2 * r - m + 2 = r + 1 + c := by omega
        rw [hsub]; nlinarith
      have hc0 : c = 0 := by nlinarith
      omega
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hge
      have hsq : 4 * (m * (2 * r - m + 2)) + c ^ 2 = 4 * (r + 1) ^ 2 := by
        have hsub : 2 * r - m + 2 + c = r + 1 := by omega
        nlinarith
      have hc0 : c = 0 := by nlinarith
      omega
  have hsub : 2 * r - (r + 1) + 2 = r + 1 := by omega
  have hiso := totalCoalitionGraph_iso_starClique_of_card_parts_eq hP.1
    (by dsimp only [m] at hm_eq; omega)
    (by dsimp only [m] at hm_eq; rw [hcard, hm_eq, hΔ_eq, hsub]; ring)
    (Or.inl (by dsimp only [m] at hm_eq; omega))
  have h1 : (G.maxDegree + 2) / 2 = m := by rw [hm_eq, hΔ_eq]; omega
  have h2 : G.maxDegree / 2 = G.maxDegree - m + 1 := by rw [hm_eq, hΔ_eq]; omega
  rw [h1, h2]
  exact hiso

/-- For $\Delta(G) \ge 6$ even with $TC(G) = (\Delta(G) + 2)^2 / 4$, the optimal total coalition
graph is unique up to isomorphism across all optimal total coalition partitions. -/
theorem totalCoalitionGraph_unique_of_even_ge_six [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) (heven : Even G.maxDegree)
    (hΔ : 6 ≤ G.maxDegree) (hTC : totalCoalitionNumber G = (G.maxDegree + 2) ^ 2 / 4)
    {P₁ P₂ : Finpartition (Finset.univ : Finset V)}
    (hP₁ : IsOptimalTotalCoalitionPartition G P₁) (hP₂ : IsOptimalTotalCoalitionPartition G P₂) :
    Nonempty (totalCoalitionGraph G P₁ ≃g totalCoalitionGraph G P₂) := by
  obtain ⟨e₁⟩ := totalCoalitionGraph_iso_of_even_ge_six hG heven hΔ hTC hP₁
  obtain ⟨e₂⟩ := totalCoalitionGraph_iso_of_even_ge_six hG heven hΔ hTC hP₂
  exact ⟨e₁.trans e₂.symm⟩

/-- When $\Delta(G)$ is odd and $TC(G) = \frac{\Delta(G) + 1}{2} \frac{\Delta(G) + 3}{2}$, any
optimal total coalition graph has matching number $\frac{\Delta(G) + 1}{2}$ or
$\frac{\Delta(G) + 3}{2}$. -/
theorem maxMatchingSize_of_odd_optimal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) (hodd : Odd G.maxDegree)
    (hTC : totalCoalitionNumber G = ((G.maxDegree + 1) / 2) * ((G.maxDegree + 3) / 2))
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P) :
    (totalCoalitionGraph G P).maxMatchingSize = (G.maxDegree + 1) / 2 ∨
      (totalCoalitionGraph G P).maxMatchingSize = (G.maxDegree + 3) / 2 := by
  obtain ⟨r, hr⟩ := hodd
  have h1 : (G.maxDegree + 1) / 2 = r + 1 := by omega
  have h2 : (G.maxDegree + 3) / 2 = r + 2 := by omega
  rw [h1, h2] at hTC ⊢
  let m := (totalCoalitionGraph G P).maxMatchingSize
  have hm_le : m ≤ 2 * r + 1 := hr ▸ totalCoalitionGraph_maxMatchingSize_le P
  have hcard : P.parts.card = (r + 1) * (r + 2) := hP.2.trans hTC
  have hm_prod : (r + 1) * (r + 2) ≤ m * (2 * r + 1 - m + 2) := by
    have := card_parts_le_maxMatchingSize_mul hG hP.1
    rw [hcard, hr] at this
    exact this
  rcases le_total m (r + 1) with hle | hge
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
    have hsq : 4 * (m * (2 * r + 1 - m + 2)) + (2 * c + 1) ^ 2 =
        4 * ((r + 1) * (r + 2)) + 1 := by
      have hsub : 2 * r + 1 - m + 2 = r + 2 + c := by omega
      rw [hsub]; nlinarith
    have hc0 : c = 0 := by nlinarith
    left; dsimp only [m] at hc; omega
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hge
    cases c with
    | zero => left; dsimp only [m] at hc; omega
    | succ c' =>
        have hsq : 4 * (m * (2 * r + 1 - m + 2)) + (2 * c' + 1) ^ 2 =
            4 * ((r + 1) * (r + 2)) + 1 := by
          have hsub : 2 * r + 1 - m + 2 + (c' + 1) = r + 2 := by omega
          nlinarith
        have hc0 : c' = 0 := by nlinarith
        right; dsimp only [m] at hc; omega

/-- When $\Delta(G) \ge 5$ is odd, $TC(G) = \frac{\Delta(G) + 1}{2}\frac{\Delta(G) + 3}{2}$, and
$\nu(TCG(G, P)) = \frac{\Delta(G) + 1}{2}$, $TCG(G, P)$ is isomorphic to
`starCliqueGraph ((Δ + 1) / 2) ((Δ + 1) / 2)`. -/
theorem totalCoalitionGraph_iso_of_odd_ge_five_eq_left [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hodd : Odd G.maxDegree) (hΔ : 5 ≤ G.maxDegree)
    (hTC : totalCoalitionNumber G = ((G.maxDegree + 1) / 2) * ((G.maxDegree + 3) / 2))
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P)
    (hm : (totalCoalitionGraph G P).maxMatchingSize = (G.maxDegree + 1) / 2) :
    Nonempty (totalCoalitionGraph G P ≃g
      starCliqueGraph ((G.maxDegree + 1) / 2) ((G.maxDegree + 1) / 2)) := by
  obtain ⟨r, hr⟩ := hodd
  have hr2 : 2 ≤ r := by omega
  have h1 : (G.maxDegree + 1) / 2 = r + 1 := by omega
  have h2 : (G.maxDegree + 3) / 2 = r + 2 := by omega
  have h3 : G.maxDegree - (r + 1) + 2 = r + 2 := by omega
  have hiso := totalCoalitionGraph_iso_starClique_of_card_parts_eq hP.1
    (by rw [hm]; omega)
    (by rw [hP.2, hTC, hm, h1, h2, h3, mul_comm])
    (Or.inl (by rw [hm]; omega))
  have hm1 : (totalCoalitionGraph G P).maxMatchingSize = (G.maxDegree + 1) / 2 := hm
  have hm2 : G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1 =
      (G.maxDegree + 1) / 2 := by rw [hm]; omega
  rw [hm2, hm1] at hiso
  exact hiso

/-- When $\Delta(G) \ge 5$ is odd, $TC(G) = \frac{\Delta(G) + 1}{2}\frac{\Delta(G) + 3}{2}$, and
$\nu(TCG(G, P)) = \frac{\Delta(G) + 3}{2}$, $TCG(G, P)$ is isomorphic to
`starCliqueGraph ((Δ + 3) / 2) ((Δ - 1) / 2)`. -/
theorem totalCoalitionGraph_iso_of_odd_ge_five_eq_right [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hodd : Odd G.maxDegree) (hΔ : 5 ≤ G.maxDegree)
    (hTC : totalCoalitionNumber G = ((G.maxDegree + 1) / 2) * ((G.maxDegree + 3) / 2))
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P)
    (hm : (totalCoalitionGraph G P).maxMatchingSize = (G.maxDegree + 3) / 2) :
    Nonempty (totalCoalitionGraph G P ≃g
      starCliqueGraph ((G.maxDegree + 3) / 2) ((G.maxDegree - 1) / 2)) := by
  obtain ⟨r, hr⟩ := hodd
  have hr2 : 2 ≤ r := by omega
  have hbranch : 2 ≤ G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize ∨
      (G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize = 1 ∧
        2 ≤ (totalCoalitionGraph G P).maxMatchingSize) := by
    by_cases hr_eq : r = 2
    · right; rw [hm]; omega
    · left; rw [hm]; omega
  have hiso := totalCoalitionGraph_iso_starClique_of_card_parts_eq hP.1
    (by rw [hm]; omega)
    (by
      rw [hP.2, hTC, hm]
      have h1 : (2 * r + 1 + 3) / 2 = r + 2 := by omega
      have h2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      have hsub : G.maxDegree - (G.maxDegree + 3) / 2 + 2 = (G.maxDegree + 1) / 2 := by omega
      rw [hsub, mul_comm])
    hbranch
  have hm1 : (totalCoalitionGraph G P).maxMatchingSize = (G.maxDegree + 3) / 2 := hm
  have hm2 : G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1 =
      (G.maxDegree - 1) / 2 := by rw [hm]; omega
  rw [← hm1, ← hm2]
  exact hiso

/-- For $\Delta(G) \ge 5$ odd with $TC(G) = \frac{\Delta(G) + 1}{2}\frac{\Delta(G) + 3}{2}$,
any two optimal total coalition partitions with the same matching number in $TCG(G, \Psi)$ have
isomorphic total coalition graphs. -/
theorem totalCoalitionGraph_unique_of_odd_ge_five [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) (hodd : Odd G.maxDegree)
    (hΔ : 5 ≤ G.maxDegree)
    (hTC : totalCoalitionNumber G = ((G.maxDegree + 1) / 2) * ((G.maxDegree + 3) / 2))
    {P₁ P₂ : Finpartition (Finset.univ : Finset V)}
    (hP₁ : IsOptimalTotalCoalitionPartition G P₁) (hP₂ : IsOptimalTotalCoalitionPartition G P₂)
    (hν : (totalCoalitionGraph G P₁).maxMatchingSize =
      (totalCoalitionGraph G P₂).maxMatchingSize) :
    Nonempty (totalCoalitionGraph G P₁ ≃g totalCoalitionGraph G P₂) := by
  rcases maxMatchingSize_of_odd_optimal hG hodd hTC hP₁ with h1 | h1
  · obtain ⟨e₁⟩ := totalCoalitionGraph_iso_of_odd_ge_five_eq_left hodd hΔ hTC hP₁ h1
    obtain ⟨e₂⟩ := totalCoalitionGraph_iso_of_odd_ge_five_eq_left hodd hΔ hTC hP₂
      (hν.symm.trans h1)
    exact ⟨e₁.trans e₂.symm⟩
  · obtain ⟨e₁⟩ := totalCoalitionGraph_iso_of_odd_ge_five_eq_right hodd hΔ hTC hP₁ h1
    obtain ⟨e₂⟩ := totalCoalitionGraph_iso_of_odd_ge_five_eq_right hodd hΔ hTC hP₂
      (hν.symm.trans h1)
    exact ⟨e₁.trans e₂.symm⟩

/-- When $TC(G) = 2$ (in particular when $\Delta(G) = 1$ attains the upper bound $2$), every
optimal total coalition graph is isomorphic to $K_2$. -/
theorem totalCoalitionGraph_iso_of_maxDegree_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hTC : totalCoalitionNumber G = 2)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P) :
    Nonempty (totalCoalitionGraph G P ≃g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  have hcard : P.parts.card = 2 := hP.2.trans hTC
  let e : Fin 2 ≃ P.parts :=
    (Equiv.cast (congrArg Fin hcard.symm)).trans (P.parts.equivFin).symm
  refine ⟨⟨e.symm, fun {A B} ↦ ?_⟩⟩
  refine ⟨fun hne ↦ ?_, fun h ↦ e.symm.injective.ne h.ne⟩
  have hAB : A ≠ B := fun h ↦ hne (congrArg e.symm h)
  obtain ⟨C, hC_mem, hCA, hcoal⟩ := hP.1.2 A.1 A.2
  have hCB : C = B.1 := by
    by_contra hne_CB
    have hsub : {A.1, B.1, C} ⊆ P.parts := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> first | exact A.2 | exact B.2 | exact hC_mem
    have h3 : 3 ≤ ({A.1, B.1, C} : Finset (Finset V)).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne_CB)]
      simp [Subtype.coe_ne_coe.mpr hAB, hCA.symm]
    have := h3.trans (Finset.card_le_card hsub)
    omega
  simpa [totalCoalitionGraph_adj, hCB] using hcoal

private lemma iso_of_fin4 {α : Type*} [Fintype α] (hcard : Fintype.card α = 4)
    (H : SimpleGraph α) (G4 : SimpleGraph (Fin 4))
    (f : Fin 4 → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 4, i < j → (H.Adj (f i) (f j) ↔ G4.Adj i j)) :
    Nonempty (H ≃g G4) := by
  let e : Fin 4 ≃ α := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simpa using hcard.symm⟩)
  refine ⟨⟨e.symm, fun {x y} ↦ ?_⟩⟩
  suffices h : ∀ i j : Fin 4, H.Adj (f i) (f j) ↔ G4.Adj i j by
    have hxy := (h (e.symm x) (e.symm y)).symm
    change G4.Adj (e.symm x) (e.symm y) ↔ H.Adj (e (e.symm x)) (e (e.symm y)) at hxy
    rwa [e.apply_symm_apply, e.apply_symm_apply] at hxy
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hadj i j hij
  · simp
  · rw [H.adj_comm, G4.adj_comm]
    exact hadj j i hij

private lemma fin4_vec_injective {α : Type*} {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    Function.Injective ![x₀, x₁, x₂, x₃] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;>
    first
    | rfl
    | exact (h01 hij).elim | exact (h01 hij.symm).elim
    | exact (h02 hij).elim | exact (h02 hij.symm).elim
    | exact (h03 hij).elim | exact (h03 hij.symm).elim
    | exact (h12 hij).elim | exact (h12 hij.symm).elim
    | exact (h13 hij).elim | exact (h13 hij.symm).elim
    | exact (h23 hij).elim | exact (h23 hij.symm).elim

private lemma cycleGraph_four_adj_eq (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

/-- For $\Delta(G) = 2$ with $TC(G) = 4$, every optimal total coalition graph is isomorphic to
$C_4$, $\overline{C_4} \simeq 2K_2$, or $P_4$. -/
theorem totalCoalitionGraph_cases_of_maxDegree_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    (hΔ : G.maxDegree = 2) (hTC : totalCoalitionNumber G = 4)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P) :
    Nonempty (totalCoalitionGraph G P ≃g cycleGraph 4) ∨
      Nonempty (totalCoalitionGraph G P ≃g (cycleGraph 4)ᶜ) ∨
      Nonempty (totalCoalitionGraph G P ≃g pathGraph 4) := by
  classical
  have hcard : P.parts.card = 4 := hP.2.trans hTC
  obtain ⟨M, hM, hMcard⟩ := (totalCoalitionGraph G P).exists_isMatchingSet_card_eq_maxMatchingSize
  have hm_le : (totalCoalitionGraph G P).maxMatchingSize ≤ 2 :=
    hΔ ▸ totalCoalitionGraph_maxMatchingSize_le P
  have hm_prod : 4 ≤ (totalCoalitionGraph G P).maxMatchingSize *
      (2 - (totalCoalitionGraph G P).maxMatchingSize + 2) := by
    have := card_parts_le_maxMatchingSize_mul hG hP.1
    rwa [hcard, hΔ] at this
  have hm_eq : (totalCoalitionGraph G P).maxMatchingSize = 2 := by
    interval_cases m : (totalCoalitionGraph G P).maxMatchingSize <;> omega
  have hM2 : M.card = 2 := hMcard.trans hm_eq
  obtain ⟨e₁, e₂, hne12, hMeq⟩ := Finset.card_eq_two.mp hM2
  have he1M : e₁ ∈ M := hMeq ▸ Finset.mem_insert_self _ _
  have he2M : e₂ ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨a₀, a₁, ha_eq⟩ : ∃ a₀ a₁ : P.parts, e₁ = s(a₀, a₁) := by
    induction e₁ using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
  obtain ⟨b₀, b₁, hb_eq⟩ : ∃ b₀ b₁ : P.parts, e₂ = s(b₀, b₁) := by
    induction e₂ using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
  have h01 : a₀ ≠ a₁ := by simpa [ha_eq] using hM.not_isDiag he1M
  have h23 : b₀ ≠ b₁ := by simpa [hb_eq] using hM.not_isDiag he2M
  have hdisj : Disjoint (e₁ : Set P.parts) (e₂ : Set P.parts) := hM.2 he1M he2M hne12
  have ha0b0 : a₀ ≠ b₀ := fun h ↦ Set.disjoint_left.mp hdisj
    (ha_eq ▸ Sym2.mem_mk_left a₀ a₁) (hb_eq ▸ h ▸ Sym2.mem_mk_left b₀ b₁)
  have ha0b1 : a₀ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdisj
    (ha_eq ▸ Sym2.mem_mk_left a₀ a₁) (hb_eq ▸ h ▸ Sym2.mem_mk_right b₀ b₁)
  have ha1b0 : a₁ ≠ b₀ := fun h ↦ Set.disjoint_left.mp hdisj
    (ha_eq ▸ Sym2.mem_mk_right a₀ a₁) (hb_eq ▸ h ▸ Sym2.mem_mk_left b₀ b₁)
  have ha1b1 : a₁ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdisj
    (ha_eq ▸ Sym2.mem_mk_right a₀ a₁) (hb_eq ▸ h ▸ Sym2.mem_mk_right b₀ b₁)
  let H := totalCoalitionGraph G P
  have hcard_H : Fintype.card P.parts = 4 := by simpa using hcard
  have hdeg_le : ∀ x : P.parts, H.degree x ≤ 2 := fun x ↦
    (H.degree_le_maxDegree x).trans (hΔ ▸ totalCoalitionGraph_maxDegree_le hP.1)
  have ha_adj : H.Adj a₀ a₁ := by simpa [H, ha_eq] using hM.1 he1M
  have hb_adj : H.Adj b₀ b₁ := by simpa [H, hb_eq] using hM.1 he2M
  have h_le_one : ∀ u v w : P.parts, v ≠ w → H.Adj u v → H.Adj u w →
      ∀ z : P.parts, z ≠ v → z ≠ w → ¬ H.Adj u z := by
    intro u v w hvw huv huw z hzv hzw huz
    have hsub : {v, w, z} ⊆ H.neighborFinset u := by
      intro x hx
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : 3 ≤ ({v, w, z} : Finset P.parts).card := by
      rw [Finset.card_insert_of_notMem (by simp [hvw, hzv.symm]), Finset.card_pair hzw.symm]
    have := (h3.trans (Finset.card_le_card hsub)).trans_eq (card_neighborFinset_eq_degree H u)
    have := hdeg_le u
    omega
  by_cases ha0b0_adj : H.Adj a₀ b₀ <;> by_cases ha0b1_adj : H.Adj a₀ b₁
  · exact (h_le_one a₀ a₁ b₀ ha1b0 ha_adj ha0b0_adj b₁ ha1b1.symm h23.symm ha0b1_adj).elim
  · by_cases ha1b0_adj : H.Adj a₁ b₀ <;> by_cases ha1b1_adj : H.Adj a₁ b₁
    · exact (h_le_one a₁ a₀ b₀ ha0b0 ha_adj.symm ha1b0_adj b₁ ha0b1.symm h23.symm ha1b1_adj).elim
    · exact (h_le_one b₀ b₁ a₀ ha0b1.symm hb_adj ha0b0_adj.symm a₁
        ha1b1 h01.symm ha1b0_adj.symm).elim
    · left
      refine iso_of_fin4 hcard_H H (cycleGraph 4) ![a₀, a₁, b₁, b₀]
        (fin4_vec_injective h01 ha0b1 ha0b0 ha1b1 ha1b0 h23.symm) fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [ha_adj, ha0b1_adj, ha0b0_adj, ha1b1_adj, ha1b0_adj, hb_adj.symm,
            cycleGraph_four_adj_eq]
    · right; right
      refine iso_of_fin4 hcard_H H (pathGraph 4) ![a₁, a₀, b₀, b₁]
        (fin4_vec_injective h01.symm ha1b0 ha1b1 ha0b0 ha0b1 h23) fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [ha_adj.symm, ha1b0_adj, ha1b1_adj, ha0b0_adj, ha0b1_adj, hb_adj, pathGraph_adj]
  · by_cases ha1b0_adj : H.Adj a₁ b₀ <;> by_cases ha1b1_adj : H.Adj a₁ b₁
    · exact (h_le_one a₁ a₀ b₀ ha0b0 ha_adj.symm ha1b0_adj b₁ ha0b1.symm h23.symm ha1b1_adj).elim
    · left
      refine iso_of_fin4 hcard_H H (cycleGraph 4) ![a₀, a₁, b₀, b₁]
        (fin4_vec_injective h01 ha0b0 ha0b1 ha1b0 ha1b1 h23) fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [ha_adj, ha0b0_adj, ha0b1_adj, ha1b0_adj, ha1b1_adj, hb_adj,
            cycleGraph_four_adj_eq]
    · exact (h_le_one b₁ b₀ a₀ ha0b0.symm hb_adj.symm ha0b1_adj.symm a₁
        ha1b0 h01.symm ha1b1_adj.symm).elim
    · right; right
      refine iso_of_fin4 hcard_H H (pathGraph 4) ![a₁, a₀, b₁, b₀]
        (fin4_vec_injective h01.symm ha1b1 ha1b0 ha0b1 ha0b0 h23.symm) fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [ha_adj.symm, ha1b1_adj, ha1b0_adj, ha0b1_adj, ha0b0_adj, hb_adj.symm,
            pathGraph_adj]
  · by_cases ha1b0_adj : H.Adj a₁ b₀ <;> by_cases ha1b1_adj : H.Adj a₁ b₁
    · exact (h_le_one a₁ a₀ b₀ ha0b0 ha_adj.symm ha1b0_adj b₁ ha0b1.symm h23.symm ha1b1_adj).elim
    · right; right
      refine iso_of_fin4 hcard_H H (pathGraph 4) ![a₀, a₁, b₀, b₁]
        (fin4_vec_injective h01 ha0b0 ha0b1 ha1b0 ha1b1 h23) fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [ha_adj, ha0b0_adj, ha0b1_adj, ha1b0_adj, ha1b1_adj, hb_adj, pathGraph_adj]
    · right; right
      refine iso_of_fin4 hcard_H H (pathGraph 4) ![a₀, a₁, b₁, b₀]
        (fin4_vec_injective h01 ha0b1 ha0b0 ha1b1 ha1b0 h23.symm) fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [ha_adj, ha0b1_adj, ha0b0_adj, ha1b1_adj, ha1b0_adj, hb_adj.symm, pathGraph_adj]
    · right; left
      have hb0a1_nadj : ¬ H.Adj b₀ a₁ := fun h ↦ ha1b0_adj h.symm
      refine iso_of_fin4 hcard_H H (cycleGraph 4)ᶜ ![a₀, b₀, a₁, b₁]
        (fin4_vec_injective ha0b0 h01 ha0b1 ha1b0.symm h23 ha1b1) fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [ha0b0_adj, ha_adj, ha0b1_adj, hb0a1_nadj, hb_adj, ha1b1_adj,
            cycleGraph_four_adj_eq]

/-- For $\Delta(G) = 4$ with $TC(G) = 9$, every optimal total coalition graph is isomorphic to
`starCliqueGraph 3 2`. -/
theorem totalCoalitionGraph_iso_of_maxDegree_eq_four [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    (hΔ : G.maxDegree = 4) (hTC : totalCoalitionNumber G = 9)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P) :
    Nonempty (totalCoalitionGraph G P ≃g starCliqueGraph 3 2) := by
  have hcard : P.parts.card = 9 := hP.2.trans hTC
  have hm_le : (totalCoalitionGraph G P).maxMatchingSize ≤ 4 :=
    hΔ ▸ totalCoalitionGraph_maxMatchingSize_le P
  have hm_prod : 9 ≤ (totalCoalitionGraph G P).maxMatchingSize *
      (4 - (totalCoalitionGraph G P).maxMatchingSize + 2) := by
    have := card_parts_le_maxMatchingSize_mul hG hP.1
    rwa [hcard, hΔ] at this
  have hm_eq : (totalCoalitionGraph G P).maxMatchingSize = 3 := by
    interval_cases m : (totalCoalitionGraph G P).maxMatchingSize <;> omega
  have hiso := totalCoalitionGraph_iso_starClique_of_card_parts_eq hP.1
    (by rw [hm_eq, hΔ]; omega)
    (by rw [hcard, hm_eq, hΔ])
    (Or.inr ⟨by rw [hm_eq, hΔ], by rw [hm_eq]; omega⟩)
  have h2 : G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1 = 2 := by
    rw [hm_eq, hΔ]
  rw [h2, hm_eq] at hiso
  exact hiso

/-- For $\Delta(G) = 3$ with $TC(G) = 6$, the matching number of any optimal total coalition
graph is either `2` or `3`. -/
theorem maxMatchingSize_eq_two_or_three_of_maxDegree_eq_three [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    (hΔ : G.maxDegree = 3) (hTC : totalCoalitionNumber G = 6)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P) :
    (totalCoalitionGraph G P).maxMatchingSize = 2 ∨
      (totalCoalitionGraph G P).maxMatchingSize = 3 := by
  have hodd : Odd G.maxDegree := hΔ ▸ ⟨1, rfl⟩
  have hTC' : totalCoalitionNumber G = ((G.maxDegree + 1) / 2) * ((G.maxDegree + 3) / 2) := by
    rw [hTC, hΔ]
  have h := maxMatchingSize_of_odd_optimal hG hodd hTC' hP
  rwa [hΔ] at h

/-- For $\Delta(G) = 3$ with $TC(G) = 6$, every optimal total coalition graph with matching number
`2` is isomorphic to `starCliqueGraph 2 2`. -/
theorem totalCoalitionGraph_iso_of_maxDegree_eq_three_matching_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree = 3) (hTC : totalCoalitionNumber G = 6)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P)
    (hm : (totalCoalitionGraph G P).maxMatchingSize = 2) :
    Nonempty (totalCoalitionGraph G P ≃g starCliqueGraph 2 2) := by
  have hiso := totalCoalitionGraph_iso_starClique_of_card_parts_eq hP.1
    (by rw [hm, hΔ]; omega)
    (by rw [hP.2, hTC, hm, hΔ])
    (Or.inr ⟨by rw [hm, hΔ], by rw [hm]⟩)
  have h2 : G.maxDegree - (totalCoalitionGraph G P).maxMatchingSize + 1 = 2 := by
    rw [hm, hΔ]
  rw [h2, hm] at hiso
  exact hiso

end UniquenessTheorems

end Papers.arxiv_2301_09979
