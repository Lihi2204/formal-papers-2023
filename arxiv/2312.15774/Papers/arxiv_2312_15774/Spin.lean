module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic

/-!
# Ghatak-Sherrington Spin Alphabet and Replica-Pair Index Set

This module defines the canonical single-site spin alphabet
`Spin` ($\{0, \pm 1, \dots, \pm \mathcal{S}\}$) and the
ordered replica-pair index set `ReplicaPairs`
($\mathcal{C}_n = \{(k, l) \in [n]^2 : k \le l\}$) for the mean-field Ghatak-Sherrington spin
glass model, together with spin-flip involution, real-cast norm/moment bounds, and replica-pair
support sets.

## Main declarations

- **Spin alphabet**: `Spin`, `Spin.zero`, `Spin.top`, `Spin.bot`, `Spin.one`, `Spin.negOne`,
  `Spin.flipEquiv`, `Spin.card`, `Spin.toReal`, `Spin.toReal_zero`, `Spin.toReal_neg`,
  `Spin.abs_toReal_le`, `Spin.toReal_sq_nonneg`, `Spin.toReal_sq_le`, `Spin.toReal_pow_four_le`.
- **Ordered replica pairs**: `ReplicaPairs`, `ReplicaPairs.fst`, `ReplicaPairs.snd`,
  `ReplicaPairs.support`, `ReplicaPairs.interCard`, `ReplicaPairs.card_support_eq_one_iff`,
  `ReplicaPairs.card_support_eq_two_iff`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\Sigma_{N,\mathcal{S}} = \{0, \pm 1, \dots, \pm \mathcal{S}\}^N`, lines 92–94,
    442): `Spin`, `Spin.toReal`, `Spin.abs_toReal_le`.
  - Section 1.1 (`\label{thm:main}`, lines 215–222) and Section 2.1 (`\label{ssec:notation}`,
    line 448): `ReplicaPairs`, `ReplicaPairs.support`, `ReplicaPairs.interCard`.
-/

public section

namespace Papers.arxiv_2312_15774

/-- Single-site spin alphabet $\{-\mathcal{S}, \dots, \mathcal{S}\} \subseteq \mathbb{Z}$ for the
Ghatak-Sherrington model with maximum spin magnitude `S`. -/
abbrev Spin (S : ℕ) : Type := Set.Icc (-(S : ℤ)) (S : ℤ)

namespace Spin

/-- The zero spin $0 \in \{-\mathcal{S}, \dots, \mathcal{S}\}$, present for every `S : ℕ`. -/
def zero (S : ℕ) : Spin S :=
  ⟨0, ⟨by omega, by omega⟩⟩

/-- Top spin $+\mathcal{S} \in \{-\mathcal{S}, \dots, \mathcal{S}\}$. -/
def top (S : ℕ) : Spin S :=
  ⟨(S : ℤ), ⟨by omega, le_rfl⟩⟩

/-- Bottom spin $-\mathcal{S} \in \{-\mathcal{S}, \dots, \mathcal{S}\}$. -/
def bot (S : ℕ) : Spin S :=
  ⟨-(S : ℤ), ⟨le_rfl, by omega⟩⟩

/-- Unit positive spin $+1 \in \{-\mathcal{S}, \dots, \mathcal{S}\}$ when `1 ≤ S`. -/
def one {S : ℕ} (hS : 1 ≤ S) : Spin S :=
  ⟨1, ⟨by omega, by omega⟩⟩

/-- Unit negative spin $-1 \in \{-\mathcal{S}, \dots, \mathcal{S}\}$ when `1 ≤ S`. -/
def negOne {S : ℕ} (hS : 1 ≤ S) : Spin S :=
  ⟨-1, ⟨by omega, by omega⟩⟩

/-- Default element $0$ of the spin alphabet `Spin S`. -/
scoped instance instInhabitedSpin (S : ℕ) : Inhabited (Spin S) := ⟨zero S⟩

/-- Negation $s \mapsto -s$ on the symmetric spin alphabet `Spin S`. -/
scoped instance instNegSpin (S : ℕ) : Neg (Spin S) where
  neg s := ⟨-s.1, ⟨by have := s.2.2; omega, by have := s.2.1; omega⟩⟩

@[scoped simp]
theorem val_neg {S : ℕ} (s : Spin S) : (-s).1 = -s.1 := by rfl

/-- Spin negation on `Spin S` is involutive. -/
scoped instance instInvolutiveNegSpin (S : ℕ) : InvolutiveNeg (Spin S) where
  neg_neg s := Subtype.ext (neg_neg s.1)

/-- Spin-flip involution $s \mapsto -s$ as an equivalence on `Spin S`. -/
def flipEquiv (S : ℕ) : Spin S ≃ Spin S :=
  Equiv.neg (Spin S)

@[simp]
theorem flipEquiv_apply {S : ℕ} (s : Spin S) : flipEquiv S s = -s := by rfl

@[simp]
theorem flipEquiv_symm (S : ℕ) : (flipEquiv S).symm = flipEquiv S := by rfl

/-- Cardinality of the single-site spin alphabet `Spin S` is $2\mathcal{S} + 1$. -/
theorem card (S : ℕ) : Fintype.card (Spin S) = 2 * S + 1 := by
  rw [Fintype.card_ofFinset (Finset.Icc (-(S : ℤ)) (S : ℤ)) (fun _ ↦ Finset.mem_Icc),
    Int.card_Icc]
  omega

/-- Real value of a spin $s \in \mathrm{Spin}(S)$. -/
def toReal {S : ℕ} (s : Spin S) : ℝ :=
  (s.1 : ℝ)

@[simp]
theorem toReal_mk {S : ℕ} (z : ℤ) (hz : z ∈ Set.Icc (-(S : ℤ)) (S : ℤ)) :
    toReal (⟨z, hz⟩ : Spin S) = (z : ℝ) := by rfl

@[simp]
theorem toReal_zero (S : ℕ) : toReal (zero S) = 0 := by
  simp [toReal, zero]

@[simp]
theorem toReal_top (S : ℕ) : toReal (top S) = (S : ℝ) := by
  simp [toReal, top]

@[simp]
theorem toReal_bot (S : ℕ) : toReal (bot S) = -(S : ℝ) := by
  simp [toReal, bot]

@[simp]
theorem toReal_one {S : ℕ} (hS : 1 ≤ S) : toReal (one hS) = 1 := by
  simp [toReal, one]

@[simp]
theorem toReal_negOne {S : ℕ} (hS : 1 ≤ S) : toReal (negOne hS) = -1 := by
  simp [toReal, negOne]

@[simp]
theorem toReal_neg {S : ℕ} (s : Spin S) : toReal (-s) = -toReal s := by
  simp [toReal]

theorem neg_le_toReal {S : ℕ} (s : Spin S) : -(S : ℝ) ≤ toReal s := by
  unfold toReal
  have h : ((-(S : ℤ) : ℤ) : ℝ) ≤ (s.1 : ℝ) := Int.cast_le.mpr s.2.1
  simpa using h

theorem toReal_le {S : ℕ} (s : Spin S) : toReal s ≤ (S : ℝ) := by
  unfold toReal
  have h : (s.1 : ℝ) ≤ ((S : ℤ) : ℝ) := Int.cast_le.mpr s.2.2
  simpa using h

/-- Pointwise spin magnitude bound $|s| \le \mathcal{S}$. -/
theorem abs_toReal_le {S : ℕ} (s : Spin S) : |toReal s| ≤ (S : ℝ) :=
  abs_le.mpr ⟨neg_le_toReal s, toReal_le s⟩

theorem toReal_sq_nonneg {S : ℕ} (s : Spin S) : 0 ≤ (toReal s) ^ 2 :=
  sq_nonneg _

/-- Pointwise squared spin bound $s^2 \le \mathcal{S}^2$. -/
theorem toReal_sq_le {S : ℕ} (s : Spin S) : (toReal s) ^ 2 ≤ (S : ℝ) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_toReal_le s) 2

/-- Pointwise fourth-power spin bound $s^4 \le \mathcal{S}^4$. -/
theorem toReal_pow_four_le {S : ℕ} (s : Spin S) : (toReal s) ^ 4 ≤ (S : ℝ) ^ 4 := by
  calc
    (toReal s) ^ 4 = ((toReal s) ^ 2) ^ 2 := by ring
    _ ≤ ((S : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (toReal_sq_le s) 2
    _ = (S : ℝ) ^ 4 := by ring

end Spin

/-- Ordered replica pairs $\mathcal{C}_n := \{(k, l) \in [n]^2 : k \le l\}$ indexing the
non-redundant entries of the overlap and self-overlap array among `n` replicas. -/
abbrev ReplicaPairs (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≤ p.2}

namespace ReplicaPairs

/-- First replica index $k$ of $(k, l) \in \mathcal{C}_n$. -/
abbrev fst {n : ℕ} (p : ReplicaPairs n) : Fin n := p.1.1

/-- Second replica index $l$ of $(k, l) \in \mathcal{C}_n$. -/
abbrev snd {n : ℕ} (p : ReplicaPairs n) : Fin n := p.1.2

theorem fst_le_snd {n : ℕ} (p : ReplicaPairs n) : p.fst ≤ p.snd := p.2

/-- Underlying replica support $\{k, l\} \subseteq [n]$ of $(k, l) \in \mathcal{C}_n$, of
cardinality $1$ for self-overlaps ($k = l$) and $2$ for distinct-replica overlaps ($k < l$). -/
def support {n : ℕ} (p : ReplicaPairs n) : Finset (Fin n) :=
  {p.fst, p.snd}

/-- Overlap-support intersection size $|\{k, l\} \cap \{k', l'\}|$ appearing in Theorem 1.3
(`\label{thm:main}`). -/
def interCard {n : ℕ} (p q : ReplicaPairs n) : ℕ :=
  (p.support ∩ q.support).card

@[simp]
theorem card_support_eq_one_iff {n : ℕ} (p : ReplicaPairs n) :
    p.support.card = 1 ↔ p.fst = p.snd := by
  unfold support
  by_cases h : p.fst = p.snd
  · simp [h]
  · simp [Finset.card_pair h, h]

@[simp]
theorem card_support_eq_two_iff {n : ℕ} (p : ReplicaPairs n) :
    p.support.card = 2 ↔ p.fst ≠ p.snd := by
  unfold support
  by_cases h : p.fst = p.snd
  · simp [h]
  · simp [Finset.card_pair h, h]

end ReplicaPairs

end Papers.arxiv_2312_15774
