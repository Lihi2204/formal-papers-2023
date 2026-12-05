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

public import PaperLib.Combinatorics.Ramsey.BergelsonLeibman
public import PaperLib.Combinatorics.Ramsey.VanDerWaerden

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Theoretical Bounds on Polynomial van der Waerden Numbers

This module formalizes Section 4 of *"On SAT Solvers and Ramsey-type Numbers"* (`arXiv:2312.01159`,
`ramseysat.tex`):

1. **General Polynomial van der Waerden Theorem (Theorem 4.1)**: For any `c : ℕ` and any finite
   family `P : Finset (Polynomial ℤ)` of zero-constant-term polynomials (`∀ p ∈ P, p.eval 0 = 0`),
   there exists `n > c` such that every `c`-coloring of `[n] = {1, ..., n}` admits positive
   integers `a` and `d` making `{a, a + p(d) | p ∈ P}` monochromatic inside `[n]`.
2. **Van der Square and Van der Cube Numbers (Corollaries 4.1 & 4.2)**: We define power-difference
   avoidance and Ramsey numbers `Papers.«arxiv-2312.01159».vanDerPow p c`, specializing to the
   van der Square number $R_c(VS)$ (`Papers.«arxiv-2312.01159».vanDerSquare c`) and the van der
   Cube number $R_c(VC)$ (`Papers.«arxiv-2312.01159».vanDerCube c`), proving `c < vanDerSquare c`
   and `c < vanDerCube c` for all `c`.
3. **Exact value $R_2(VS) = 5$ (Theorem 4.2)**: Proved via the alternating $2$-coloring on `[4]`
   and forced alternating parity on `[5]`.
4. **Upper bound $R_3(VS) \le 68$ (Theorem 4.3)**: Proved via the forced coloring step
   `1=B, 10=R, 26=G → 17=R` and unit propagation reaching a contradiction by `51 ≤ 68`.

## Main declarations

- `Papers.«arxiv-2312.01159».poly_vanDerWaerden_theorem`: Theorem 4.1 (general polynomial van der
  Waerden theorem on `[n]` for zero-constant integer polynomials).
- `Papers.«arxiv-2312.01159».HasMonoPowDiff`, `Papers.«arxiv-2312.01159».HasMonoPowDiffIccOne`,
  `Papers.«arxiv-2312.01159».hasMonoPowDiff_comp_finEquivIccOne_iff`,
  `Papers.«arxiv-2312.01159».IsPowDiffRamsey`,
  `Papers.«arxiv-2312.01159».isPowDiffRamsey_iff_iccOne`,
  `Papers.«arxiv-2312.01159».vanDerPow`, `Papers.«arxiv-2312.01159».vanDerSquare`,
  `Papers.«arxiv-2312.01159».vanDerCube`: power-difference Ramsey predicates and van der Square
  / van der Cube numbers.
- `Papers.«arxiv-2312.01159».exists_isPowDiffRamsey`, `Papers.«arxiv-2312.01159».lt_vanDerPow`,
  `Papers.«arxiv-2312.01159».isPowDiffRamsey_vanDerPow`,
  `Papers.«arxiv-2312.01159».vanDerPow_le_iff`,
  `Papers.«arxiv-2312.01159».lt_vanDerPow_iff`, `Papers.«arxiv-2312.01159».vanDerSquare_theorem`,
  `Papers.«arxiv-2312.01159».vanDerCube_theorem`: Corollaries 4.1 & 4.2.
- `Papers.«arxiv-2312.01159».twoFourAltColoring`,
  `Papers.«arxiv-2312.01159».not_hasMonoPowDiff_twoFourAltColoring`,
  `Papers.«arxiv-2312.01159».isPowDiffRamsey_two_five_two`,
  `Papers.«arxiv-2312.01159».vanDerSquare_two_eq_five`,
  `Papers.«arxiv-2312.01159».vanDerSquare_two_ne_four`: Theorem 4.2 ($R_2(VS) = 5$).
- `Papers.«arxiv-2312.01159».vanDerSquare_three_forced_seventeen`,
  `Papers.«arxiv-2312.01159».isPowDiffRamsey_two_68_three`,
  `Papers.«arxiv-2312.01159».vanDerSquare_three_le_68`: Theorem 4.3 ($R_3(VS) \le 68$).

## Source correspondence

Formalizes Section 4 of `ramseysat.tex` (`arXiv:2312.01159`):
- Theorem 4.1 (`ramseysat.tex`, lines 188–189):
  `Papers.«arxiv-2312.01159».poly_vanDerWaerden_theorem`.
- Corollary 4.1 (`ramseysat.tex`, lines 196–198): `Papers.«arxiv-2312.01159».vanDerSquare`,
  `Papers.«arxiv-2312.01159».vanDerSquare_theorem`,
  `Papers.«arxiv-2312.01159».vanDerPow_le_iff`, `Papers.«arxiv-2312.01159».lt_vanDerPow`,
  `Papers.«arxiv-2312.01159».isPowDiffRamsey_vanDerPow`.
- Corollary 4.2 (`ramseysat.tex`, lines 199–201): `Papers.«arxiv-2312.01159».vanDerCube`,
  `Papers.«arxiv-2312.01159».vanDerCube_theorem`.
- Theorem 4.2 & Table 1 (`ramseysat.tex`, lines 203–216):
  `Papers.«arxiv-2312.01159».twoFourAltColoring`,
  `Papers.«arxiv-2312.01159».vanDerSquare_two_eq_five`.
- Theorem 4.3 & Table 2 (`ramseysat.tex`, lines 217–230):
  `Papers.«arxiv-2312.01159».vanDerSquare_three_forced_seventeen`,
  `Papers.«arxiv-2312.01159».vanDerSquare_three_le_68`.

## Formalization notes

In Section 5 (`ramseysat.tex`, line 245), the prose mentions "$R_2(VS) = 4$" when comparing to
Theorem 4.2, whereas Theorem 4.2 (`ramseysat.tex`, line 204) proves $R_2(VS) = 5$ (the maximum
avoiding interval length is $4$, while the van der Square threshold is $5$). Both
`vanDerSquare_two_ne_four` and `vanDerSquare_two_eq_five` are proved here.
-/

@[expose] public section

namespace Papers.arxiv_2312_01159

open Combinatorics

/-! ### 1. General Polynomial van der Waerden Theorem (Theorem 4.1) -/

/-- **Theorem 4.1 (General Polynomial van der Waerden Theorem)**: For every `c : ℕ` and every
finite set `P` of polynomials in `ℤ[X]` with zero constant term, there exists `n > c` such that
for every `c`-coloring of `[n] = {1, ..., n}`, there exist positive integers `a` and `d` such that
`a` and all `a + p(d)` (`p ∈ P`) belong to `[n]` and have the same color. -/
theorem poly_vanDerWaerden_theorem (c : ℕ) (P : Finset (Polynomial ℤ))
    (hP : ∀ p ∈ P, p.eval 0 = 0) :
    ∃ n : ℕ, c < n ∧
      ∀ χ : {x : ℕ // 1 ≤ x ∧ x ≤ n} → Fin c,
        ∃ (col : Fin c) (a d : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n),
          1 ≤ d ∧ χ ⟨a, ha1, han⟩ = col ∧
            ∀ p ∈ P, ∃ h : 1 ≤ (a : ℤ) + p.eval (d : ℤ) ∧ (a : ℤ) + p.eval (d : ℤ) ≤ n,
              χ ⟨((a : ℤ) + p.eval (d : ℤ)).toNat, by omega, by omega⟩ = col := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · exact ⟨1, Nat.zero_lt_one, fun χ ↦ Fin.elim0 (χ ⟨1, le_rfl, le_rfl⟩)⟩
  · obtain ⟨B, K, hK, hmono⟩ := exists_mono_poly_int (κ := Fin c) P hP
    let pairs : Finset (Polynomial ℤ × ℕ) := P ×ˢ Finset.Icc 1 K
    let Mneg : ℕ := pairs.sup fun q ↦ (-q.1.eval (q.2 : ℤ)).toNat
    let Mpos : ℕ := pairs.sup fun q ↦ (q.1.eval (q.2 : ℤ)).toNat
    let S : ℕ := B + Mneg + 1
    let n : ℕ := max (S + B + Mpos) (c + 1)
    refine ⟨n, by omega, fun χ ↦ ?_⟩
    let col₀ : Fin c := ⟨0, hc_pos⟩
    let χZ : ℤ → Fin c := fun z ↦
      if h : 1 ≤ z + (S : ℤ) ∧ z + (S : ℤ) ≤ n then
        χ ⟨(z + (S : ℤ)).toNat, by omega, by omega⟩
      else col₀
    obtain ⟨aZ, d, col, haZ, hd1, hdK, hca, hcp⟩ := hmono χZ
    have ha_nn : 1 ≤ aZ + (S : ℤ) := by
      have := (abs_le.mp haZ).1
      omega
    have ha_le : aZ + (S : ℤ) ≤ n := by
      have := (abs_le.mp haZ).2
      omega
    let a : ℕ := (aZ + (S : ℤ)).toNat
    have ha_cast : (a : ℤ) = aZ + (S : ℤ) := Int.toNat_of_nonneg (by omega)
    have ha1 : 1 ≤ a := by omega
    have han : a ≤ n := by omega
    have hca' : χ ⟨a, ha1, han⟩ = col := by
      have hcond : 1 ≤ aZ + (S : ℤ) ∧ aZ + (S : ℤ) ≤ n := ⟨ha_nn, ha_le⟩
      simpa [χZ, hcond, a] using hca
    refine ⟨col, a, d, ha1, han, hd1, hca', fun p hp ↦ ?_⟩
    have hqmem : (p, d) ∈ pairs := Finset.mem_product.mpr ⟨hp, Finset.mem_Icc.mpr ⟨hd1, hdK⟩⟩
    have hle_neg : (-p.eval (d : ℤ)).toNat ≤ Mneg :=
      Finset.le_sup (f := fun q : Polynomial ℤ × ℕ ↦ (-q.1.eval (q.2 : ℤ)).toNat) hqmem
    have hle_pos : (p.eval (d : ℤ)).toNat ≤ Mpos :=
      Finset.le_sup (f := fun q : Polynomial ℤ × ℕ ↦ (q.1.eval (q.2 : ℤ)).toNat) hqmem
    have hlow : -(Mneg : ℤ) ≤ p.eval (d : ℤ) := by omega
    have hhigh : p.eval (d : ℤ) ≤ (Mpos : ℤ) := by omega
    have hbounds : 1 ≤ (a : ℤ) + p.eval (d : ℤ) ∧ (a : ℤ) + p.eval (d : ℤ) ≤ n := by
      have hab : -(B : ℤ) ≤ aZ ∧ aZ ≤ (B : ℤ) := abs_le.mp haZ
      omega
    refine ⟨hbounds, ?_⟩
    have heqZ : aZ + p.eval (d : ℤ) + (S : ℤ) = (a : ℤ) + p.eval (d : ℤ) := by omega
    have hcp' := hcp p hp
    simp only [χZ, heqZ, hbounds, and_self, ↓reduceDIte] at hcp'
    exact hcp'

/-! ### 2. Power-difference Ramsey numbers $R_c(VS)$ and $R_c(VC)$ -/

section PowerDiffDefinitions

variable {κ κ' : Type*}

/-- A coloring `col : Fin n → κ` contains a monochromatic pair `{a, a + d ^ p}` with `1 ≤ d`. -/
def HasMonoPowDiff (p n : ℕ) (col : Fin n → κ) : Prop :=
  ∃ (r : κ) (a d : ℕ), 1 ≤ d ∧ ∃ (ha : a < n) (had : a + d ^ p < n),
    col ⟨a, ha⟩ = r ∧ col ⟨a + d ^ p, had⟩ = r

/-- Definitional equality for `HasMonoPowDiff`. -/
theorem hasMonoPowDiff_def (p n : ℕ) (col : Fin n → κ) :
    HasMonoPowDiff p n col =
      (∃ (r : κ) (a d : ℕ), 1 ≤ d ∧ ∃ (ha : a < n) (had : a + d ^ p < n),
        col ⟨a, ha⟩ = r ∧ col ⟨a + d ^ p, had⟩ = r) := rfl

/-- Unfolding equivalence for `HasMonoPowDiff`. -/
@[simp, grind =] theorem hasMonoPowDiff_iff {p n : ℕ} {col : Fin n → κ} :
    HasMonoPowDiff p n col ↔
      ∃ (r : κ) (a d : ℕ), 1 ≤ d ∧ ∃ (ha : a < n) (had : a + d ^ p < n),
        col ⟨a, ha⟩ = r ∧ col ⟨a + d ^ p, had⟩ = r := Iff.rfl

/-- `1`-indexed `[n]` version of `HasMonoPowDiff`. -/
def HasMonoPowDiffIccOne (p n : ℕ) (col : {x : ℕ // 1 ≤ x ∧ x ≤ n} → κ) : Prop :=
  ∃ (r : κ) (a d : ℕ) (ha1 : 1 ≤ a), 1 ≤ d ∧
    ∃ (han : a ≤ n) (had : a + d ^ p ≤ n),
      col ⟨a, ⟨ha1, han⟩⟩ = r ∧
      col ⟨a + d ^ p, ⟨Nat.le_add_right_of_le ha1, had⟩⟩ = r

/-- Definitional equality for `HasMonoPowDiffIccOne`. -/
theorem hasMonoPowDiffIccOne_def (p n : ℕ) (col : {x : ℕ // 1 ≤ x ∧ x ≤ n} → κ) :
    HasMonoPowDiffIccOne p n col =
      (∃ (r : κ) (a d : ℕ) (ha1 : 1 ≤ a), 1 ≤ d ∧
        ∃ (han : a ≤ n) (had : a + d ^ p ≤ n),
          col ⟨a, ⟨ha1, han⟩⟩ = r ∧
          col ⟨a + d ^ p, ⟨Nat.le_add_right_of_le ha1, had⟩⟩ = r) := rfl

/-- Unfolding equivalence for `HasMonoPowDiffIccOne`. -/
@[simp, grind =] theorem hasMonoPowDiffIccOne_iff {p n : ℕ}
    {col : {x : ℕ // 1 ≤ x ∧ x ≤ n} → κ} :
    HasMonoPowDiffIccOne p n col ↔
      ∃ (r : κ) (a d : ℕ) (ha1 : 1 ≤ a), 1 ≤ d ∧
        ∃ (han : a ≤ n) (had : a + d ^ p ≤ n),
          col ⟨a, ⟨ha1, han⟩⟩ = r ∧
          col ⟨a + d ^ p, ⟨Nat.le_add_right_of_le ha1, had⟩⟩ = r := Iff.rfl

/-- Equivalence between `HasMonoPowDiff` on `Fin n` and `HasMonoPowDiffIccOne` on `[n]` via
`Nat.finEquivIccOne`. -/
theorem hasMonoPowDiff_comp_finEquivIccOne_iff {p n : ℕ}
    {col : {x : ℕ // 1 ≤ x ∧ x ≤ n} → κ} :
    HasMonoPowDiff p n (col ∘ Nat.finEquivIccOne n) ↔ HasMonoPowDiffIccOne p n col := by
  refine ⟨fun ⟨r, a, d, hd, ha, had, h1, h2⟩ ↦ ?_,
    fun ⟨r, a, d, ha1, hd, han, had, h1, h2⟩ ↦ ?_⟩
  · refine ⟨r, a + 1, d, by omega, hd, by omega, by omega, ?_, ?_⟩
    · simpa [Nat.finEquivIccOne_def] using h1
    · exact (congrArg col (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega))).symm.trans h2
  · refine ⟨r, a - 1, d, hd, by omega, by omega, ?_, ?_⟩
    · exact (congrArg col (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega))).trans h1
    · exact (congrArg col (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega))).trans h2

/-- Upward persistence of `HasMonoPowDiff` along `Fin.castLE hmn`. -/
theorem HasMonoPowDiff.of_castLE {p m n : ℕ} {col : Fin n → κ} (hmn : m ≤ n)
    (h : HasMonoPowDiff p m (fun x ↦ col (Fin.castLE hmn x))) : HasMonoPowDiff p n col := by
  rcases h with ⟨r, a, d, hd, ha, had, h1, h2⟩
  exact ⟨r, a, d, hd, lt_of_lt_of_le ha hmn, lt_of_lt_of_le had hmn, h1, h2⟩

/-- Pushforward of `HasMonoPowDiff` along a palette map `f : κ → κ'`. -/
theorem HasMonoPowDiff.map_color {p n : ℕ} {col : Fin n → κ} (f : κ → κ')
    (h : HasMonoPowDiff p n col) : HasMonoPowDiff p n (f ∘ col) := by
  rcases h with ⟨r, a, d, hd, ha, had, h1, h2⟩
  exact ⟨f r, a, d, hd, ha, had, congrArg f h1, congrArg f h2⟩

/-- Ambient length `n` is `p`-th power difference Ramsey for `c` colors if every `Fin c`-coloring
of `Fin n` contains two monochromatic elements `d ^ p` apart (`1 ≤ d`). -/
def IsPowDiffRamsey (p n c : ℕ) : Prop :=
  ∀ col : Fin n → Fin c, HasMonoPowDiff p n col

/-- Definitional equality for `IsPowDiffRamsey`. -/
theorem isPowDiffRamsey_def (p n c : ℕ) :
    IsPowDiffRamsey p n c = ∀ col : Fin n → Fin c, HasMonoPowDiff p n col := rfl

/-- Unfolding equivalence for `IsPowDiffRamsey`. -/
@[simp, grind =] theorem isPowDiffRamsey_iff {p n c : ℕ} :
    IsPowDiffRamsey p n c ↔ ∀ col : Fin n → Fin c, HasMonoPowDiff p n col := Iff.rfl

/-- `1`-indexed `[n]` characterization of `IsPowDiffRamsey`. -/
theorem isPowDiffRamsey_iff_iccOne {p n c : ℕ} :
    IsPowDiffRamsey p n c ↔
      ∀ col : {x : ℕ // 1 ≤ x ∧ x ≤ n} → Fin c, HasMonoPowDiffIccOne p n col := by
  refine ⟨fun h col ↦ hasMonoPowDiff_comp_finEquivIccOne_iff.mp (h (col ∘ Nat.finEquivIccOne n)),
    fun h col ↦ ?_⟩
  have h' := hasMonoPowDiff_comp_finEquivIccOne_iff.mpr (h (col ∘ (Nat.finEquivIccOne n).symm))
  have hcomp : (col ∘ (Nat.finEquivIccOne n).symm) ∘ Nat.finEquivIccOne n = col := by
    ext x; simp
  rwa [hcomp] at h'

/-- Upward persistence of `IsPowDiffRamsey` in ambient length `n`. -/
theorem IsPowDiffRamsey.mono_left {p m n c : ℕ} (hmn : m ≤ n) (hm : IsPowDiffRamsey p m c) :
    IsPowDiffRamsey p n c :=
  fun col ↦ (hm fun x ↦ col (Fin.castLE hmn x)).of_castLE hmn

/-- The `p`-th power van der Waerden number: least positive integer `n` such that every
`c`-coloring of `[n]` contains a monochromatic pair `d ^ p` apart (`1 ≤ d`). -/
noncomputable def vanDerPow (p c : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ IsPowDiffRamsey p n c}

/-- Definitional equality for `vanDerPow`. -/
theorem vanDerPow_def (p c : ℕ) :
    vanDerPow p c = sInf {n : ℕ | 0 < n ∧ IsPowDiffRamsey p n c} := rfl

/-- The van der Square number $R_c(VS)$ (`vanDerPow 2 c`). -/
noncomputable def vanDerSquare (c : ℕ) : ℕ := vanDerPow 2 c

/-- Definitional equality for `vanDerSquare`. -/
theorem vanDerSquare_def (c : ℕ) : vanDerSquare c = vanDerPow 2 c := rfl

/-- The van der Cube number $R_c(VC)$ (`vanDerPow 3 c`). -/
noncomputable def vanDerCube (c : ℕ) : ℕ := vanDerPow 3 c

/-- Definitional equality for `vanDerCube`. -/
theorem vanDerCube_def (c : ℕ) : vanDerCube c = vanDerPow 3 c := rfl

end PowerDiffDefinitions

/-- No interval `[n]` of length `n ≤ c` (`1 ≤ c`) forces a monochromatic `p`-th power difference:
the injective identity coloring assigns distinct colors to distinct elements, and `1 ≤ d ^ p`. -/
theorem not_isPowDiffRamsey_of_le {p n c : ℕ} (hn : n ≤ c) (hc : 1 ≤ c) :
    ¬ IsPowDiffRamsey p n c := by
  intro h
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain ⟨_, _, _, _, ha, _⟩ := h fun _ ↦ ⟨0, hc⟩
    omega
  · obtain ⟨_, a, d, hd, _, had, h1, h2⟩ := h fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hn⟩
    have hdp : 1 ≤ d ^ p := Nat.one_le_pow p d hd
    have heq : a = a + d ^ p := by simpa using congrArg Fin.val (h1.trans h2.symm)
    omega

/-- Existence of $p$-th power difference Ramsey thresholds `n > c` for `1 ≤ p` as an immediate
consequence of Theorem 4.1 applied to `{X ^ p}`. -/
theorem exists_isPowDiffRamsey (p c : ℕ) (hp : 1 ≤ p) :
    ∃ n : ℕ, c < n ∧ IsPowDiffRamsey p n c := by
  let poly : Polynomial ℤ := Polynomial.X ^ p
  have hpoly0 : poly.eval 0 = 0 := by simp [poly, zero_pow (Nat.ne_of_gt hp)]
  obtain ⟨n, hgt, hvdw⟩ := poly_vanDerWaerden_theorem c {poly} fun q hq ↦ by
    obtain rfl := Finset.mem_singleton.mp hq
    exact hpoly0
  refine ⟨n, hgt, isPowDiffRamsey_iff_iccOne.mpr fun col ↦ ?_⟩
  obtain ⟨r, a, d, ha1, han, hd1, hca, hcp⟩ := hvdw col
  obtain ⟨hb, hcd⟩ := hcp poly (Finset.mem_singleton_self poly)
  have heval : poly.eval (d : ℤ) = ((d ^ p : ℕ) : ℤ) := by simp [poly]
  have hle_n : a + d ^ p ≤ n := by omega
  have htoNat : ((a : ℤ) + poly.eval (d : ℤ)).toNat = a + d ^ p := by omega
  refine ⟨r, a, d, ha1, hd1, han, hle_n, hca, ?_⟩
  convert hcd using 2
  ext
  exact htoNat.symm

/-- Strict lower bound `c < vanDerPow p c` for `1 ≤ p`. -/
theorem lt_vanDerPow {p c : ℕ} (hp : 1 ≤ p) : c < vanDerPow p c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · obtain ⟨n, hgt, hram⟩ := exists_isPowDiffRamsey p 0 hp
    exact (Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ IsPowDiffRamsey p m 0}) ⟨n, hgt, hram⟩).1
  · by_contra! hle
    obtain ⟨n, hgt, hram⟩ := exists_isPowDiffRamsey p c hp
    have hmem : vanDerPow p c ∈ {m : ℕ | 0 < m ∧ IsPowDiffRamsey p m c} :=
      Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ IsPowDiffRamsey p m c})
        ⟨n, lt_of_le_of_lt (Nat.zero_le c) hgt, hram⟩
    exact not_isPowDiffRamsey_of_le hle hc hmem.2

/-- Attainment of `vanDerPow p c` for `1 ≤ p`. -/
theorem isPowDiffRamsey_vanDerPow {p c : ℕ} (hp : 1 ≤ p) :
    IsPowDiffRamsey p (vanDerPow p c) c := by
  obtain ⟨n, hgt, hram⟩ := exists_isPowDiffRamsey p c hp
  exact (Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ IsPowDiffRamsey p m c})
    ⟨n, lt_of_le_of_lt (Nat.zero_le c) hgt, hram⟩).2

/-- Threshold equivalence for `vanDerPow p c` (`1 ≤ p`, `1 ≤ c`). -/
@[simp, grind =] theorem vanDerPow_le_iff {p c n : ℕ} (hp : 1 ≤ p) (hc : 1 ≤ c) :
    vanDerPow p c ≤ n ↔ IsPowDiffRamsey p n c := by
  refine ⟨fun hle ↦ (isPowDiffRamsey_vanDerPow hp).mono_left hle, fun hram ↦ ?_⟩
  have hn : 0 < n := by
    by_contra! h0
    have h0' : n = 0 := by omega
    subst h0'
    exact not_isPowDiffRamsey_of_le (Nat.zero_le c) hc hram
  exact Nat.sInf_le ⟨hn, hram⟩

/-- Strict lower-bound characterization for `vanDerPow p c` (`1 ≤ p`, `1 ≤ c`). -/
theorem lt_vanDerPow_iff {p c n : ℕ} (hp : 1 ≤ p) (hc : 1 ≤ c) :
    n < vanDerPow p c ↔ ¬ IsPowDiffRamsey p n c := by
  rw [← not_le, vanDerPow_le_iff hp hc]

/-- **Corollary 4.1 (Van der Square Numbers)**: For every `c : ℕ`, there exists `n > c` such that
every `c`-coloring of `[n]` contains two monochromatic integers `x ^ 2` apart (`1 ≤ x`), and
`R_c(VS) = vanDerSquare c` satisfies `c < vanDerSquare c`. -/
theorem vanDerSquare_theorem (c : ℕ) :
    c < vanDerSquare c ∧ IsPowDiffRamsey 2 (vanDerSquare c) c :=
  ⟨lt_vanDerPow (by omega), isPowDiffRamsey_vanDerPow (by omega)⟩

/-- **Corollary 4.2 (Van der Cube Numbers)**: For every `c : ℕ`, there exists `n > c` such that
every `c`-coloring of `[n]` contains two monochromatic integers `y ^ 3` apart (`1 ≤ y`), and
`R_c(VC) = vanDerCube c` satisfies `c < vanDerCube c`. -/
theorem vanDerCube_theorem (c : ℕ) :
    c < vanDerCube c ∧ IsPowDiffRamsey 3 (vanDerCube c) c :=
  ⟨lt_vanDerPow (by omega), isPowDiffRamsey_vanDerPow (by omega)⟩

/-! ### 3. Exact value $R_2(VS) = 5$ (Theorem 4.2) and $R_3(VS) \le 68$ (Theorem 4.3) -/

/-- Alternating `2`-coloring of `[4]` (`R, B, R, B` from Table 1 of Section 4). -/
def twoFourAltColoring (x : Fin 4) : Fin 2 := ⟨x.1 % 2, Nat.mod_lt x.1 (by decide)⟩

/-- Definitional formula for `twoFourAltColoring`. -/
theorem twoFourAltColoring_def (x : Fin 4) :
    twoFourAltColoring x = ⟨x.1 % 2, Nat.mod_lt x.1 (by decide)⟩ := rfl

/-- Underlying color value of `twoFourAltColoring x`. -/
@[simp, grind =] theorem val_twoFourAltColoring (x : Fin 4) :
    (twoFourAltColoring x).1 = x.1 % 2 := rfl

/-- `twoFourAltColoring` avoids monochromatic square differences on `Fin 4`. -/
theorem not_hasMonoPowDiff_twoFourAltColoring :
    ¬ HasMonoPowDiff 2 4 twoFourAltColoring := by
  rintro ⟨_, a, d, hd, _, had, h1, h2⟩
  have heq : a % 2 = (a + d ^ 2) % 2 := by simpa using congrArg Fin.val (h1.trans h2.symm)
  have hd_le : d ≤ 1 := by
    by_contra! hd2
    have h4 : 2 ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd2 2
    omega
  obtain rfl : d = 1 := by omega
  simp only [one_pow] at heq
  omega

/-- Every `2`-coloring of `Fin 5` contains two monochromatic elements a square apart. -/
theorem isPowDiffRamsey_two_five_two : IsPowDiffRamsey 2 5 2 := by
  intro col
  by_contra hno
  have hstep : ∀ i : Fin 4, col ⟨i.1, by omega⟩ ≠ col ⟨i.1 + 1, by omega⟩ := fun i heq ↦
    hno ⟨col ⟨i.1, by omega⟩, i.1, 1, le_rfl, by omega, by omega, rfl, heq.symm⟩
  have h01 := hstep 0
  have h12 := hstep 1
  have h23 := hstep 2
  have h34 := hstep 3
  have h04 : col 0 = col 4 := by
    have hv0 := (col 0).2; have hv1 := (col 1).2; have hv2 := (col 2).2
    have hv3 := (col 3).2; have hv4 := (col 4).2
    have hn01 : (col 0).1 ≠ (col 1).1 := fun h ↦ h01 (Fin.ext h)
    have hn12 : (col 1).1 ≠ (col 2).1 := fun h ↦ h12 (Fin.ext h)
    have hn23 : (col 2).1 ≠ (col 3).1 := fun h ↦ h23 (Fin.ext h)
    have hn34 : (col 3).1 ≠ (col 4).1 := fun h ↦ h34 (Fin.ext h)
    exact Fin.ext (by omega)
  exact hno ⟨col 0, 0, 2, by omega, by omega, by omega, rfl, by simpa using h04.symm⟩

/-- **Theorem 4.2**: Exact evaluation $R_2(VS) = 5$. -/
@[simp] theorem vanDerSquare_two_eq_five : vanDerSquare 2 = 5 := by
  apply le_antisymm
  · exact (vanDerPow_le_iff (by omega) (by omega)).mpr isPowDiffRamsey_two_five_two
  · have h4 : 4 < vanDerSquare 2 := (lt_vanDerPow_iff (by omega) (by omega)).mpr
      fun h ↦ not_hasMonoPowDiff_twoFourAltColoring (h twoFourAltColoring)
    omega

/-- Disproof of the Section 5 typographical reference "$R_2(VS) = 4$"
(`ramseysat.tex`, line 245). -/
theorem vanDerSquare_two_ne_four : vanDerSquare 2 ≠ 4 := by
  rw [vanDerSquare_two_eq_five]
  decide

/-- Forced coloring step from Table 2 of Section 4: in any square-difference-free `Fin 3`-coloring
of `Fin 68` where `0` (`1`) is `b`, `9` (`10`) is `r`, and `25` (`26`) is `g`, index `16` (`17`)
must have color `r`. -/
theorem vanDerSquare_three_forced_seventeen {col : Fin 68 → Fin 3}
    (hno : ¬ HasMonoPowDiff 2 68 col) {r b g : Fin 3}
    (h0 : col 0 = b) (h9 : col 9 = r) (h25 : col 25 = g) : col 16 = r := by
  have hbr : b ≠ r := fun heq ↦
    hno ⟨r, 0, 3, by omega, by omega, by omega, h0.trans heq, by simpa using h9⟩
  have hgr : g ≠ r := fun heq ↦
    hno ⟨r, 9, 4, by omega, by omega, by omega, h9, by simpa using h25.trans heq⟩
  have hbg : b ≠ g := fun heq ↦
    hno ⟨b, 0, 5, by omega, by omega, by omega, h0, by simpa [heq] using h25⟩
  have h16_ne_b : col 16 ≠ b := fun heq ↦
    hno ⟨b, 0, 4, by omega, by omega, by omega, h0, by simpa using heq⟩
  have h16_ne_g : col 16 ≠ g := fun heq ↦
    hno ⟨g, 16, 3, by omega, by omega, by omega, heq, by simpa using h25⟩
  have hr3 := r.2; have hb3 := b.2; have hg3 := g.2; have h16_3 := (col 16).2
  have hbr' : b.1 ≠ r.1 := fun h ↦ hbr (Fin.ext h)
  have hgr' : g.1 ≠ r.1 := fun h ↦ hgr (Fin.ext h)
  have hbg' : b.1 ≠ g.1 := fun h ↦ hbg (Fin.ext h)
  have h1 : (col 16).1 ≠ b.1 := fun h ↦ h16_ne_b (Fin.ext h)
  have h2 : (col 16).1 ≠ g.1 := fun h ↦ h16_ne_g (Fin.ext h)
  exact Fin.ext (by omega)

/-- Every `3`-coloring of `Fin 68` contains two monochromatic elements a square apart (in fact
contradiction already occurs by index `50`). -/
theorem isPowDiffRamsey_two_68_three : IsPowDiffRamsey 2 68 3 := by
  intro col
  by_contra hno
  have hne09 : col 0 ≠ col 9 := fun heq ↦
    hno ⟨col 0, 0, 3, by omega, by omega, by omega, rfl, heq.symm⟩
  have hne9_25 : col 9 ≠ col 25 := fun heq ↦
    hno ⟨col 9, 9, 4, by omega, by omega, by omega, rfl, heq.symm⟩
  have hne0_25 : col 0 ≠ col 25 := fun heq ↦
    hno ⟨col 0, 0, 5, by omega, by omega, by omega, rfl, heq.symm⟩
  have h16 : col 16 = col 9 :=
    vanDerSquare_three_forced_seventeen hno rfl rfl rfl
  have hdiff : ∀ (a b d : ℕ) (ha : a < 68) (hb : b < 68),
      1 ≤ d → a + d ^ 2 = b → col ⟨a, ha⟩ ≠ col ⟨b, hb⟩ := by
    intro a b d ha hb hd hab heq
    exact hno ⟨col ⟨a, ha⟩, a, d, hd, ha, hab ▸ hb, rfl, by simpa [hab] using heq.symm⟩
  have h41_ne_9 : col 41 ≠ col 9 := by
    rw [← h16]; exact (hdiff 16 41 5 (by omega) (by omega) (by omega) (by decide)).symm
  have h41_ne_25 : col 41 ≠ col 25 :=
    (hdiff 25 41 4 (by omega) (by omega) (by omega) (by decide)).symm
  have h41 : col 41 = col 0 := by
    have h0v := (col 0).2; have h9v := (col 9).2; have h25v := (col 25).2; have h41v := (col 41).2
    have e09 : (col 0).1 ≠ (col 9).1 := fun h ↦ hne09 (Fin.ext h)
    have e925 : (col 9).1 ≠ (col 25).1 := fun h ↦ hne9_25 (Fin.ext h)
    have e025 : (col 0).1 ≠ (col 25).1 := fun h ↦ hne0_25 (Fin.ext h)
    have e1 : (col 41).1 ≠ (col 9).1 := fun h ↦ h41_ne_9 (Fin.ext h)
    have e2 : (col 41).1 ≠ (col 25).1 := fun h ↦ h41_ne_25 (Fin.ext h)
    exact Fin.ext (by omega)
  have h34_ne_9 : col 34 ≠ col 9 :=
    (hdiff 9 34 5 (by omega) (by omega) (by omega) (by decide)).symm
  have h34_ne_25 : col 34 ≠ col 25 :=
    (hdiff 25 34 3 (by omega) (by omega) (by omega) (by decide)).symm
  have h34 : col 34 = col 0 := by
    have h0v := (col 0).2; have h9v := (col 9).2; have h25v := (col 25).2; have h34v := (col 34).2
    have e09 : (col 0).1 ≠ (col 9).1 := fun h ↦ hne09 (Fin.ext h)
    have e925 : (col 9).1 ≠ (col 25).1 := fun h ↦ hne9_25 (Fin.ext h)
    have e025 : (col 0).1 ≠ (col 25).1 := fun h ↦ hne0_25 (Fin.ext h)
    have e1 : (col 34).1 ≠ (col 9).1 := fun h ↦ h34_ne_9 (Fin.ext h)
    have e2 : (col 34).1 ≠ (col 25).1 := fun h ↦ h34_ne_25 (Fin.ext h)
    exact Fin.ext (by omega)
  have h45_ne_9 : col 45 ≠ col 9 :=
    (hdiff 9 45 6 (by omega) (by omega) (by omega) (by decide)).symm
  have h45_ne_0 : col 45 ≠ col 0 := by
    rw [← h41]; exact (hdiff 41 45 2 (by omega) (by omega) (by omega) (by decide)).symm
  have h45 : col 45 = col 25 := by
    have h0v := (col 0).2; have h9v := (col 9).2; have h25v := (col 25).2; have h45v := (col 45).2
    have e09 : (col 0).1 ≠ (col 9).1 := fun h ↦ hne09 (Fin.ext h)
    have e925 : (col 9).1 ≠ (col 25).1 := fun h ↦ hne9_25 (Fin.ext h)
    have e025 : (col 0).1 ≠ (col 25).1 := fun h ↦ hne0_25 (Fin.ext h)
    have e1 : (col 45).1 ≠ (col 9).1 := fun h ↦ h45_ne_9 (Fin.ext h)
    have e2 : (col 45).1 ≠ (col 0).1 := fun h ↦ h45_ne_0 (Fin.ext h)
    exact Fin.ext (by omega)
  have h49_ne_0 : col 49 ≠ col 0 :=
    (hdiff 0 49 7 (by omega) (by omega) (by omega) (by decide)).symm
  have h49_ne_25 : col 49 ≠ col 25 := by
    rw [← h45]; exact (hdiff 45 49 2 (by omega) (by omega) (by omega) (by decide)).symm
  have h49 : col 49 = col 9 := by
    have h0v := (col 0).2; have h9v := (col 9).2; have h25v := (col 25).2; have h49v := (col 49).2
    have e09 : (col 0).1 ≠ (col 9).1 := fun h ↦ hne09 (Fin.ext h)
    have e925 : (col 9).1 ≠ (col 25).1 := fun h ↦ hne9_25 (Fin.ext h)
    have e025 : (col 0).1 ≠ (col 25).1 := fun h ↦ hne0_25 (Fin.ext h)
    have e1 : (col 49).1 ≠ (col 0).1 := fun h ↦ h49_ne_0 (Fin.ext h)
    have e2 : (col 49).1 ≠ (col 25).1 := fun h ↦ h49_ne_25 (Fin.ext h)
    exact Fin.ext (by omega)
  have h50_ne_25 : col 50 ≠ col 25 :=
    (hdiff 25 50 5 (by omega) (by omega) (by omega) (by decide)).symm
  have h50_ne_0 : col 50 ≠ col 0 := by
    rw [← h34]; exact (hdiff 34 50 4 (by omega) (by omega) (by omega) (by decide)).symm
  have h50_ne_9 : col 50 ≠ col 9 := by
    rw [← h49]; exact (hdiff 49 50 1 (by omega) (by omega) (by omega) (by decide)).symm
  have h0v := (col 0).2; have h9v := (col 9).2; have h25v := (col 25).2; have h50v := (col 50).2
  have e09 : (col 0).1 ≠ (col 9).1 := fun h ↦ hne09 (Fin.ext h)
  have e925 : (col 9).1 ≠ (col 25).1 := fun h ↦ hne9_25 (Fin.ext h)
  have e025 : (col 0).1 ≠ (col 25).1 := fun h ↦ hne0_25 (Fin.ext h)
  have e1 : (col 50).1 ≠ (col 0).1 := fun h ↦ h50_ne_0 (Fin.ext h)
  have e2 : (col 50).1 ≠ (col 9).1 := fun h ↦ h50_ne_9 (Fin.ext h)
  have e3 : (col 50).1 ≠ (col 25).1 := fun h ↦ h50_ne_25 (Fin.ext h)
  omega

/-- **Theorem 4.3**: Upper bound $R_3(VS) \le 68$. -/
theorem vanDerSquare_three_le_68 : vanDerSquare 3 ≤ 68 :=
  (vanDerPow_le_iff (by omega) (by omega)).mpr isPowDiffRamsey_two_68_three

end Papers.arxiv_2312_01159

end
