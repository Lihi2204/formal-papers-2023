module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Canakci, Hannah Christenson, Robert
   Fleischman, William Gasarch, Nicole McNabb, and Daniel Smolyak, "On SAT Solvers and Ramsey-type
   Numbers", arXiv:2312.01159 (ramseysat.tex, 2023-12-02), https://arxiv.org/abs/2312.01159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.Ramsey.VanDerWaerden

/-!
# Introduction: Party Problem, Ramsey's Theorem, and Van der Waerden's Theorem

This module formalizes the introductory definitions and background theorems from Section 1 of
*"On SAT Solvers and Ramsey-type Numbers"* (`arXiv:2312.01159`, `ramseysat.tex`):

1. **The party problem ($R(3, 3) = 6$)**: Every $2$-edge-coloring of the complete graph $K_6$
   (both on `Fin 6` and on `[6] = {1, ..., 6}`) contains a monochromatic triangle $K_3$, whereas
   $K_5$ admits a $2$-edge-coloring without a monochromatic $K_3$.
2. **Ramsey's theorem (Theorem 1.1)**: For positive integers $a, b \ge 1$, there exists a smallest
   positive integer $R(a, b)$ (`SimpleGraph.cliqueRamsey a b`) such that every $2$-coloring of the
   edges of $K_{R(a, b)}$ contains a monochromatic red $K_a$ or blue $K_b$.
3. **Van der Waerden's theorem (Theorem 1.2)**: For positive integers $c, k \ge 1$, there exists a
   smallest positive integer $n$ (`Combinatorics.strictVdWNumber c k`) such that every
   $c$-coloring of `[n] = {1, ..., n}` contains a monochromatic arithmetic progression
   $\{a, a + d, \dots, a + (k - 1)d\}$ with $1 \le a < n$ and $1 \le d < n$; for $k \ge 2$, this
   coincides with `Nat.vanDerWaerden c k`, and for $k = 1$ it equals $2$.

## Main declarations

- `Papers.«arxiv-2312.01159».iccOneIsoTop`: graph isomorphism between `⊤ : SimpleGraph (Fin n)` and
  `⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ n}`.
- `Papers.«arxiv-2312.01159».party_problem_six`, `Papers.«arxiv-2312.01159».party_problem_not_five`,
  `Papers.«arxiv-2312.01159».party_problem_iccOne_six`,
  `Papers.«arxiv-2312.01159».party_problem_iccOne_not_five`:
  the party problem ($R(3, 3) = 6$ and failure at $5$).
- `Papers.«arxiv-2312.01159».one_le_cliqueRamsey`, `Papers.«arxiv-2312.01159».ramsey_theorem`,
  `Papers.«arxiv-2312.01159».ramsey_theorem_iccOne`: Theorem 1.1
  (existence and minimality of $R(a, b) \ge 1$).
- `Papers.«arxiv-2312.01159».HasStrictMonoAP`, `Papers.«arxiv-2312.01159».IsStrictVdWRamsey`,
  `Papers.«arxiv-2312.01159».strictVdWNumber`,
  `Papers.«arxiv-2312.01159».isStrictVdWRamsey_iff_isArithProgRamsey`,
  `Papers.«arxiv-2312.01159».strictVdWNumber_eq_vanDerWaerden`,
  `Papers.«arxiv-2312.01159».strictVdWNumber_one_right`,
  `Papers.«arxiv-2312.01159».vanDerWaerden_theorem`: Theorem 1.2 on `[n]`
  with `1 ≤ a < n` and `1 ≤ d < n`.

## Source correspondence

Formalizes Section 1 of `ramseysat.tex` (`arXiv:2312.01159`):
- Party problem (`ramseysat.tex`, lines 51–60): `Papers.«arxiv-2312.01159».party_problem_six`,
  `Papers.«arxiv-2312.01159».party_problem_not_five`,
  `Papers.«arxiv-2312.01159».party_problem_iccOne_six`,
  `Papers.«arxiv-2312.01159».party_problem_iccOne_not_five`.
- Theorem 1.1 (`ramseysat.tex`, lines 69–73): `Papers.«arxiv-2312.01159».one_le_cliqueRamsey`,
  `Papers.«arxiv-2312.01159».ramsey_theorem`, `Papers.«arxiv-2312.01159».ramsey_theorem_iccOne`.
- Theorem 1.2 (`ramseysat.tex`, lines 84–86): `Papers.«arxiv-2312.01159».HasStrictMonoAP`,
  `Papers.«arxiv-2312.01159».IsStrictVdWRamsey`, `Papers.«arxiv-2312.01159».strictVdWNumber`,
  `Papers.«arxiv-2312.01159».vanDerWaerden_theorem`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01159

open Combinatorics

/-! ### 1. Complete graphs on `[n]` and the party problem -/

/-- Canonical graph isomorphism between the complete graph on `Fin n` and the complete graph on
`{x : ℕ // 1 ≤ x ∧ x ≤ n}` induced by `Nat.finEquivIccOne n`. -/
def iccOneIsoTop (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ n}) where
  toEquiv := Nat.finEquivIccOne n
  map_rel_iff' := by simp

/-- Definitional unfolding of `iccOneIsoTop`. -/
theorem iccOneIsoTop_def (n : ℕ) :
    iccOneIsoTop n = { toEquiv := Nat.finEquivIccOne n, map_rel_iff' := by simp } := rfl

/-- Underlying natural-number value of `iccOneIsoTop n x`. -/
@[simp, grind =] theorem coe_iccOneIsoTop_apply (n : ℕ) (x : Fin n) :
    ((iccOneIsoTop n x : {x : ℕ // 1 ≤ x ∧ x ≤ n}) : ℕ) = x.1 + 1 := rfl

/-- The party problem on `6` vertices: every `2`-coloring of the edges of $K_6$ contains a
monochromatic triangle $K_3$. -/
theorem party_problem_six :
    (⊤ : SimpleGraph (Fin 6)).IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3))
      (⊤ : SimpleGraph (Fin 3)) := by
  rw [← SimpleGraph.cliqueRamsey_le_iff, SimpleGraph.cliqueRamsey_three_three]

/-- The party problem fails on `5` vertices: there exists a `2`-coloring of the edges of $K_5$
with no monochromatic triangle $K_3$. -/
theorem party_problem_not_five :
    ¬ (⊤ : SimpleGraph (Fin 5)).IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3))
      (⊤ : SimpleGraph (Fin 3)) := by
  rw [← SimpleGraph.lt_cliqueRamsey_iff, SimpleGraph.cliqueRamsey_three_three]
  omega

/-- The party problem on `[6] = {1, ..., 6}`: every `2`-coloring of the edges of the complete
graph on `{1, ..., 6}` contains a monochromatic triangle on `{1, 2, 3}`. -/
theorem party_problem_iccOne_six :
    (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ 6}).IsEdgeRamsey₂
      (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ 3})
      (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ 3}) := by
  rw [← (iccOneIsoTop 6).isEdgeRamsey₂_iff,
    ← SimpleGraph.isEdgeRamsey₂_iff_of_target_iso (iccOneIsoTop 3) (iccOneIsoTop 3)]
  exact party_problem_six

/-- The party problem fails on `[5] = {1, ..., 5}`. -/
theorem party_problem_iccOne_not_five :
    ¬ (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ 5}).IsEdgeRamsey₂
      (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ 3})
      (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ 3}) := by
  rw [← (iccOneIsoTop 5).isEdgeRamsey₂_iff,
    ← SimpleGraph.isEdgeRamsey₂_iff_of_target_iso (iccOneIsoTop 3) (iccOneIsoTop 3)]
  exact party_problem_not_five

/-! ### 2. Ramsey's theorem (Theorem 1.1) -/

/-- For positive integers `a` and `b`, the Ramsey number `SimpleGraph.cliqueRamsey a b` is
positive (`1 ≤ SimpleGraph.cliqueRamsey a b`). -/
theorem one_le_cliqueRamsey {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ SimpleGraph.cliqueRamsey a b := by
  calc
    1 = SimpleGraph.cliqueRamsey 1 1 := (SimpleGraph.cliqueRamsey_one_left le_rfl).symm
    _ ≤ SimpleGraph.cliqueRamsey a b := SimpleGraph.cliqueRamsey_mono ha hb

/-- **Theorem 1.1 (Ramsey's Theorem)**: For positive integers `a` and `b`, there exists a smallest
positive integer `n` (`SimpleGraph.cliqueRamsey a b`) such that every `2`-coloring of the edges
of `K_n` contains a monochromatic red `K_a` or a monochromatic blue `K_b`. -/
theorem ramsey_theorem {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 1 ≤ n ∧
      (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin a)) (⊤ : SimpleGraph (Fin b)) ∧
      ∀ m : ℕ, 1 ≤ m →
        (⊤ : SimpleGraph (Fin m)).IsEdgeRamsey₂
          (⊤ : SimpleGraph (Fin a)) (⊤ : SimpleGraph (Fin b)) → n ≤ m :=
  ⟨SimpleGraph.cliqueRamsey a b, one_le_cliqueRamsey ha hb,
    SimpleGraph.isEdgeRamsey₂_top_cliqueRamsey a b,
    fun _ _ hm ↦ SimpleGraph.cliqueRamsey_le_iff.mpr hm⟩

/-- **Theorem 1.1 (Ramsey's Theorem on `[n]`)**: Equivalent formulation with vertex sets
`{x : ℕ // 1 ≤ x ∧ x ≤ n}`. -/
theorem ramsey_theorem_iccOne {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 1 ≤ n ∧
      (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ n}).IsEdgeRamsey₂
        (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ a})
        (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ b}) ∧
      ∀ m : ℕ, 1 ≤ m →
        (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ m}).IsEdgeRamsey₂
          (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ a})
          (⊤ : SimpleGraph {x : ℕ // 1 ≤ x ∧ x ≤ b}) → n ≤ m := by
  obtain ⟨n, hn, hram, hmin⟩ := ramsey_theorem ha hb
  refine ⟨n, hn, ?_, fun m hm hramm ↦ ?_⟩
  · rw [← (iccOneIsoTop n).isEdgeRamsey₂_iff,
      ← SimpleGraph.isEdgeRamsey₂_iff_of_target_iso (iccOneIsoTop a) (iccOneIsoTop b)]
    exact hram
  · rw [← (iccOneIsoTop m).isEdgeRamsey₂_iff,
      ← SimpleGraph.isEdgeRamsey₂_iff_of_target_iso (iccOneIsoTop a) (iccOneIsoTop b)] at hramm
    exact hmin m hm hramm

/-! ### 3. Van der Waerden's theorem (Theorem 1.2) -/

/-- A coloring `χ : {x : ℕ // 1 ≤ x ∧ x ≤ n} → κ` contains a monochromatic arithmetic sequence
`{a, a + d, ..., a + (k - 1) * d}` with positive integers `a < n` and `d < n`. -/
def HasStrictMonoAP (n k : ℕ) {κ : Type*} (χ : {x : ℕ // 1 ≤ x ∧ x ≤ n} → κ) : Prop :=
  ∃ (col : κ) (a d : ℕ), 1 ≤ a ∧ a < n ∧ 1 ≤ d ∧ d < n ∧
    ∀ u : ℕ, u < k → ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ n, χ ⟨a + u * d, h⟩ = col

/-- Definitional equality for `HasStrictMonoAP`. -/
theorem hasStrictMonoAP_def (n k : ℕ) {κ : Type*} (χ : {x : ℕ // 1 ≤ x ∧ x ≤ n} → κ) :
    HasStrictMonoAP n k χ =
      (∃ (col : κ) (a d : ℕ), 1 ≤ a ∧ a < n ∧ 1 ≤ d ∧ d < n ∧
        ∀ u : ℕ, u < k → ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ n, χ ⟨a + u * d, h⟩ = col) := rfl

/-- Unfolding equivalence for `HasStrictMonoAP`. -/
@[simp, grind =]
theorem hasStrictMonoAP_iff {n k : ℕ} {κ : Type*} {χ : {x : ℕ // 1 ≤ x ∧ x ≤ n} → κ} :
    HasStrictMonoAP n k χ ↔
      ∃ (col : κ) (a d : ℕ), 1 ≤ a ∧ a < n ∧ 1 ≤ d ∧ d < n ∧
        ∀ u : ℕ, u < k → ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ n, χ ⟨a + u * d, h⟩ = col := Iff.rfl

/-- Positive integer `n` is a strict van der Waerden bound for `c` colors and length `k` if
`1 ≤ n` and every `Fin c`-coloring of `[n]` contains a monochromatic `k`-term progression with
`1 ≤ a < n` and `1 ≤ d < n`. -/
def IsStrictVdWRamsey (c k n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ χ : {x : ℕ // 1 ≤ x ∧ x ≤ n} → Fin c, HasStrictMonoAP n k χ

/-- Definitional equality for `IsStrictVdWRamsey`. -/
theorem isStrictVdWRamsey_def (c k n : ℕ) :
    IsStrictVdWRamsey c k n =
      (1 ≤ n ∧ ∀ χ : {x : ℕ // 1 ≤ x ∧ x ≤ n} → Fin c, HasStrictMonoAP n k χ) := rfl

/-- Unfolding equivalence for `IsStrictVdWRamsey`. -/
@[simp, grind =]
theorem isStrictVdWRamsey_iff {c k n : ℕ} :
    IsStrictVdWRamsey c k n ↔
      1 ≤ n ∧ ∀ χ : {x : ℕ // 1 ≤ x ∧ x ≤ n} → Fin c, HasStrictMonoAP n k χ := Iff.rfl

/-- Least positive integer satisfying `IsStrictVdWRamsey c k n`. -/
noncomputable def strictVdWNumber (c k : ℕ) : ℕ := sInf {n : ℕ | IsStrictVdWRamsey c k n}

/-- Definitional equality for `strictVdWNumber`. -/
theorem strictVdWNumber_def (c k : ℕ) :
    strictVdWNumber c k = sInf {n : ℕ | IsStrictVdWRamsey c k n} := rfl

/-- Upward persistence of `IsStrictVdWRamsey` in the ambient interval length `n`. -/
theorem IsStrictVdWRamsey.mono_left {c k m n : ℕ} (hmn : m ≤ n)
    (hm : IsStrictVdWRamsey c k m) : IsStrictVdWRamsey c k n := by
  refine ⟨le_trans hm.1 hmn, fun χ ↦ ?_⟩
  let χ' : {x : ℕ // 1 ≤ x ∧ x ≤ m} → Fin c := fun x ↦ χ ⟨x.1, x.2.1, le_trans x.2.2 hmn⟩
  obtain ⟨col, a, d, ha1, ham, hd1, hdm, hu⟩ := hm.2 χ'
  refine ⟨col, a, d, ha1, lt_of_lt_of_le ham hmn, hd1, lt_of_lt_of_le hdm hmn, fun u hlt ↦ ?_⟩
  obtain ⟨hmem, hcol⟩ := hu u hlt
  exact ⟨⟨hmem.1, le_trans hmem.2 hmn⟩, hcol⟩

/-- Equivalence between `IsStrictVdWRamsey c k n` and `Nat.IsArithProgRamsey` when `2 ≤ k`. -/
theorem isStrictVdWRamsey_iff_isArithProgRamsey {c k n : ℕ} (hk : 2 ≤ k) :
    IsStrictVdWRamsey c k n ↔ Nat.IsArithProgRamsey n (fun _ : Fin c ↦ k) := by
  rw [isStrictVdWRamsey_iff, Nat.isArithProgRamsey_iff_iccOne]
  refine ⟨fun ⟨_, h⟩ χ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨col, a, d, ha, _, hd, _, hu⟩ := h χ
    exact ⟨col, a, d, ha, hd, hu⟩
  · have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨_, a, d, ha, hd, hu⟩ := h fun x ↦ absurd (le_trans x.2.1 x.2.2) (by omega)
        obtain ⟨h0, _⟩ := hu 0 (by omega)
        omega
      · exact hn
    refine ⟨hn, fun χ ↦ ?_⟩
    obtain ⟨col, a, d, ha, hd, hu⟩ := h χ
    obtain ⟨h0, _⟩ := hu 0 (by omega)
    obtain ⟨h1, _⟩ := hu 1 (by omega)
    have had_le : a + d ≤ n := by simpa using h1.2
    exact ⟨col, a, d, ha, by omega, hd, by omega, hu⟩

/-- Equivalence characterization for `IsStrictVdWRamsey c 1 n` when `1 ≤ c`. -/
theorem isStrictVdWRamsey_one_iff {c n : ℕ} (hc : 1 ≤ c) :
    IsStrictVdWRamsey c 1 n ↔ 2 ≤ n := by
  rw [isStrictVdWRamsey_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hn ↦ ⟨by omega, fun χ ↦ ?_⟩⟩
  · let col₀ : Fin c := ⟨0, hc⟩
    obtain ⟨_, a, d, ha, han, _, _, _⟩ := h (fun _ ↦ col₀)
    omega
  · refine ⟨χ ⟨1, le_rfl, by omega⟩, 1, 1, le_rfl, by omega, le_rfl, by omega, fun u hu ↦ ?_⟩
    obtain rfl : u = 0 := by omega
    exact ⟨⟨le_rfl, by omega⟩, by simp⟩

/-- **Theorem 1.2 (Van der Waerden's Theorem)**: For fixed positive integers `c` and `k`, there
exists a smallest positive integer `n` (`strictVdWNumber c k`) such that all
`c`-colorings of `[n]` contain a monochromatic `k`-term arithmetic progression `{a, a+d, ...,
a+(k-1)d}` with positive integers `a < n` and `d < n`. -/
theorem vanDerWaerden_theorem {c k : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) :
    ∃ n : ℕ, IsStrictVdWRamsey c k n ∧ ∀ m : ℕ, IsStrictVdWRamsey c k m → n ≤ m := by
  have hne : {n : ℕ | IsStrictVdWRamsey c k n}.Nonempty := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact ⟨2, (isStrictVdWRamsey_one_iff hc).mpr le_rfl⟩
    · exact ⟨Nat.vanDerWaerden c k, (isStrictVdWRamsey_iff_isArithProgRamsey hk2).mpr
        (Nat.isArithProgRamsey_vanDerWaerden c k)⟩
  exact ⟨strictVdWNumber c k, Nat.sInf_mem hne, fun _ hm ↦ Nat.sInf_le hm⟩

/-- For `2 ≤ k`, `strictVdWNumber c k` equals `Nat.vanDerWaerden c k`. -/
theorem strictVdWNumber_eq_vanDerWaerden {c k : ℕ} (hk : 2 ≤ k) :
    strictVdWNumber c k = Nat.vanDerWaerden c k := by
  have hset : {n : ℕ | IsStrictVdWRamsey c k n} =
      {n : ℕ | Nat.IsArithProgRamsey n (fun _ : Fin c ↦ k)} :=
    Set.ext fun _ ↦ isStrictVdWRamsey_iff_isArithProgRamsey hk
  rw [strictVdWNumber_def, Nat.vanDerWaerden_def, Nat.multicolorVanDerWaerden_def, hset]

/-- For `1 ≤ c`, `strictVdWNumber c 1 = 2` (due to strict bounds `a, d < n`). -/
theorem strictVdWNumber_one_right {c : ℕ} (hc : 1 ≤ c) : strictVdWNumber c 1 = 2 := by
  have hset : {n : ℕ | IsStrictVdWRamsey c 1 n} = {n : ℕ | 2 ≤ n} :=
    Set.ext fun _ ↦ isStrictVdWRamsey_one_iff hc
  rw [strictVdWNumber_def, hset]
  apply le_antisymm
  · exact Nat.sInf_le (s := {n : ℕ | 2 ≤ n}) (show (2 : ℕ) ≤ 2 from le_rfl)
  · exact le_csInf (s := {n : ℕ | 2 ≤ n}) ⟨2, (show (2 : ℕ) ≤ 2 from le_rfl)⟩ fun _ hm ↦ hm

end Papers.arxiv_2312_01159

end
