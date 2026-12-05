module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.NoGoodCut
public import Papers.arxiv_2312_09999.FiveFaceBound
public import Papers.arxiv_2312_09999.SmallOrder
public import Papers.arxiv_2312_09999.ExtremalCycleModFour

/-!
# Main Theorem and Extremal Number Determination (Section 4)

Combines the minimal-counterexample exclusion from Section 3 (`not_isMinCounterexample`), the
small-order base cases $1 \le n \le 7$ (`SmallOrder`), and the cactus-block constructions $G_n$
(`ExtremalCycleModFour`) from Section 4 of Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`)
to prove Theorem 1 and the exact extremal formula
$\mathrm{ex}(n, \mathcal{C}_{0 \bmod 4}) = \lfloor \frac{19}{12}(n - 1) \rfloor$.

## Main declarations

* `thMain`: **Theorem 1** — if $G$ is a nonempty finite simple graph with
  $\lfloor \frac{19}{12}(|V(G)| - 1) \rfloor < e(G)$, then $G$ contains a cycle of length
  $0 \pmod 4$.
* `card_edgeFinset_le_of_not_hasCycleDivFour`, `card_edgeFinset_le_nat_of_not_hasCycleDivFour`:
  upper-bound forms of Theorem 1 over `ℤ`-floor and `ℕ`.
* `extremal_bound_sharp`, `ex_cycleDivFour_eq`: exact sharpness and extremal-number determination
  from Section 4 (`\label{extremal}`, lines 635–644) for every $n \ge 1$ (and connected witness
  with cycles for $n \ge 3$).

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Theorem 1 (`\label{ThMain}`, lines 108–110), Section 3
  (lines 338–616), and Section 4 (`\label{extremal}`, lines 635–644).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Proof of Theorem 1 -/

private lemma card_edgeFinset_le_fin :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬ HasCycleDivFour G →
        (G.edgeFinset.card : ℤ) ≤ ⌊(19 : ℚ) / 12 * ((n : ℚ) - 1)⌋ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn G _ hno4
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    by_cases hle7 : n ≤ 7
    · simpa [Fintype.card_fin] using card_edgeFinset_le_of_card_le_seven G
        (by simpa [Fintype.card_fin] using hle7)
        (fun v c hc hdvd ↦ hno4 ⟨v, c, hc, hdvd⟩)
    · by_contra hgt
      push Not at hgt
      refine not_isMinCounterexample (G := G)
        ⟨by simpa [Fintype.card_fin] using show 8 ≤ n by omega,
        hno4, by simpa [Fintype.card_fin] using hgt, fun m hm1 hmn H _ hH ↦ ?_⟩
      exact ih m (by simpa [Fintype.card_fin] using hmn) hm1 H hH

/-- Upper-bound form of **Theorem 1**: every nonempty finite simple graph $G$
containing no cycle of length divisible by $4$ has at most
$\lfloor \frac{19}{12}(|V(G)| - 1) \rfloor$ edges. -/
theorem card_edgeFinset_le_of_not_hasCycleDivFour {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno4 : ¬ HasCycleDivFour G) :
    (G.edgeFinset.card : ℤ) ≤ ⌊(19 : ℚ) / 12 * ((Fintype.card V : ℚ) - 1)⌋ := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun i j ↦ G.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.ne rfl⟩ }
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := fun {u v} ↦ by simp [G'] }
  have hcard_eq : G.edgeFinset.card = G'.edgeFinset.card :=
    Finset.card_bij (fun x _ ↦ Sym2.map e x)
      (fun x hx ↦ Sym2.ind (fun u v hx ↦ by rw [mem_edgeFinset] at hx ⊢; simpa [G'] using hx) x hx)
      (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
      (fun y hy ↦ Sym2.ind (fun i j hy ↦
        ⟨s(e.symm i, e.symm j),
          mem_edgeFinset.mpr (show G.Adj (e.symm i) (e.symm j) from mem_edgeFinset.mp hy),
          by simp⟩) y hy)
  rw [hcard_eq]
  exact card_edgeFinset_le_fin (Fintype.card V) Fintype.card_pos G'
    (fun h ↦ hno4 ((Iso.hasCycleDivFour_iff iso).mpr h))

/-- Natural-number upper-bound form of **Theorem 1**: every nonempty finite
simple graph $G$ containing no cycle of length divisible by $4$ satisfies
$e(G) \le 19 (|V(G)| - 1) / 12$. -/
theorem card_edgeFinset_le_nat_of_not_hasCycleDivFour {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno4 : ¬ HasCycleDivFour G) :
    G.edgeFinset.card ≤ 19 * (Fintype.card V - 1) / 12 := by
  have h := card_edgeFinset_le_of_not_hasCycleDivFour G hno4
  rw [floor_nineteen_twelfths_eq Fintype.card_pos] at h
  exact Int.ofNat_le.mp h

/-- **Theorem 1**: let $G$ be a nonempty $n$-vertex simple graph. If
$e(G) > \lfloor \frac{19}{12}(n - 1) \rfloor$, then $G$ contains a cycle of length
$0 \pmod 4$. -/
theorem thMain {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : ⌊(19 : ℚ) / 12 * ((Fintype.card V : ℚ) - 1)⌋ < (G.edgeFinset.card : ℤ)) :
    HasCycleDivFour G := by
  by_contra hno4
  exact not_le_of_gt he (card_edgeFinset_le_of_not_hasCycleDivFour G hno4)

/-! ### 2. Section 4 Sharpness and Extremal Number -/

/-- **Section 4 sharpness (`\label{extremal}`, lines 635–642)**: for every $n \ge 1$, the connected
$n$-vertex cactus-block graph `extremalCycleModFourGraph n` ($G_n$) contains no cycle of length
$0 \pmod 4$ and attains $e(G_n) = \lfloor \frac{19}{12}(n - 1) \rfloor$ (and contains a cycle for
every $n \ge 3$). -/
theorem extremal_bound_sharp (n : ℕ) (hn : 1 ≤ n) :
    (extremalCycleModFourGraph n).Connected ∧
    ¬ HasCycleDivFour (extremalCycleModFourGraph n) ∧
    ((extremalCycleModFourGraph n).edgeFinset.card : ℤ) =
      ⌊(19 : ℚ) / 12 * ((Fintype.card (Fin n) : ℚ) - 1)⌋ ∧
    (3 ≤ n → ∃ (v : Fin n) (c : (extremalCycleModFourGraph n).Walk v v), c.IsCycle) :=
  ⟨connected_extremalCycleModFourGraph n hn,
    fun ⟨v, c, hc, hdvd⟩ ↦ not_dvd_four_length_isCycle_extremalCycleModFourGraph n hn v c hc hdvd,
    by simpa [Fintype.card_fin] using card_edgeFinset_extremalCycleModFourGraph n hn,
    exists_isCycle_extremalCycleModFourGraph n⟩

/-- **Exact extremal number (`\label{extremal}`, line 644)**: for every $n \ge 1$, the maximum
number of edges in an $n$-vertex simple graph avoiding cycles of length $0 \pmod 4$ equals
$\lfloor \frac{19}{12}(n - 1) \rfloor$: every $(0 \bmod 4)$-cycle-free graph on `Fin n` has at most
$\lfloor \frac{19}{12}(n - 1) \rfloor$ edges, and a connected $(0 \bmod 4)$-cycle-free graph on
`Fin n` attains $\lfloor \frac{19}{12}(n - 1) \rfloor$ edges. -/
theorem ex_cycleDivFour_eq (n : ℕ) (hn : 1 ≤ n) :
    (∀ G : SimpleGraph (Fin n), ¬ HasCycleDivFour G →
      (G.edgeSet.ncard : ℤ) ≤ ⌊(19 : ℚ) / 12 * ((n : ℚ) - 1)⌋) ∧
    ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ ¬ HasCycleDivFour G ∧
      (G.edgeSet.ncard : ℤ) = ⌊(19 : ℚ) / 12 * ((n : ℚ) - 1)⌋ := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun G hno4 ↦ by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    simpa [Fintype.card_fin] using card_edgeFinset_le_of_not_hasCycleDivFour G hno4,
    extremalCycleModFourGraph n,
    connected_extremalCycleModFourGraph n hn,
    fun ⟨v, c, hc, hdvd⟩ ↦ not_dvd_four_length_isCycle_extremalCycleModFourGraph n hn v c hc hdvd,
    by
      rw [← (extremalCycleModFourGraph n).coe_edgeFinset, Set.ncard_coe_finset]
      exact card_edgeFinset_extremalCycleModFourGraph n hn⟩

end Papers.arxiv_2312_09999
