module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra May, Fabian Laakmann, "Accuracy
   analysis for explicit-implicit finite volume schemes on cut cell meshes", arXiv:2310.16101v1,
   https://arxiv.org/abs/2310.16101. Original paper copyright (c) 2023 Sandra May, Fabian
   Laakmann, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16101.Defs
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Periodic Multi-Block 1D Cut-Cell Mesh and Discrete Norms (`Fig: new 1d model problem`)

Formalizes the multi-block periodic 1D cut-cell mesh (`paper.tex:659-742`), consisting of $L$
identical blocks of $K + 1$ cells ($K$
Cartesian background cells of width $h$ and one cut cell of width $\alpha h$), together with the
flux-bounded MUSCL-Trap update operator `blockMusclTrapPhi`, one-step truncation error
`blockOneStepError`, Wendroff-White error-propagation decomposition `blockMusclTrap_error_decomp`,
exact discrete periodic mass conservation `sum_blockMusclTrapPhi_conservation`, and cell-weighted
discrete $L^1$ seminorm `weightedL1Seminorm`.

## Main declarations

- `Papers.arxiv_2310_16101.BlockGrid`, `blockDomainLength`, `blockDomainLength_double_halve`,
  `blockGlobalIdx`, `blockGridEquivFin`, `blockSucc`, `blockPred`, `blockSuccEquiv`
- `Papers.arxiv_2310_16101.blockCellWidth`, `blockCellLeftEdge`, `blockCellRightEdge`,
  `blockCellCenter`, `blockCellAverage`, `sum_blockCellWidth`, `blockCenterSpacing`
- `Papers.arxiv_2310_16101.blockForwardSlope`, `blockMusclFlux`, `blockTrapFlux`,
  `blockMusclTrapFlux`, `blockMusclTrapPhi`, `blockOneStepError`,
  `blockMusclTrap_error_decomp`, `sum_blockMusclTrapPhi_conservation`
- `Papers.arxiv_2310_16101.weightedL1Norm`, `weightedL1Seminorm`,
  `weightedL1Norm_le_domainLength_mul_norm`, `weightedL1Norm_eq_zero_iff`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - `\label{Fig: new 1d model problem}` (L659-742): `BlockGrid`, `blockDomainLength`,
    `blockDomainLength_double_halve`, `blockCellWidth`, `blockCellLeftEdge`, `blockCellRightEdge`,
    `blockCellCenter`, `blockCellAverage`.
  - `\label{eq: def Phi}`, L845-851: `blockMusclTrapPhi`,
    `blockOneStepError`, `blockMusclTrap_error_decomp`, `sum_blockMusclTrapPhi_conservation`.
  - L788-804: `weightedL1Norm`, `weightedL1Seminorm`, `weightedL1Norm_le_domainLength_mul_norm`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

open MeasureTheory

/-- Periodic $L$-block, $(K + 1)$-cell-per-block grid carrier for Model Problem 2
(`paper.tex:659-734`): block `b : Fin L` and local cell index
`r : Fin (K + 1)`, where `r.1 = 0` is the cut cell of width $\alpha h$ and `1 ≤ r.1 ≤ K` are the
$K$ background Cartesian cells of width $h$. -/
abbrev BlockGrid (L K : ℕ) := Fin L × Fin (K + 1)

/-- Physical domain length $D = L(K + \alpha)h$ of the $L$-block periodic cut-cell mesh
(`paper.tex:738-739`). -/
def blockDomainLength (L K : ℕ) (α h : ℝ) : ℝ :=
  (L : ℝ) * ((K : ℝ) + α) * h

theorem blockDomainLength_def (L K : ℕ) (α h : ℝ) :
    blockDomainLength L K α h = (L : ℝ) * ((K : ℝ) + α) * h := by rfl

/-- Doubling the number of blocks $L$ while halving the background mesh width $h$ preserves the
physical domain length identically (`paper.tex:732-739`). -/
theorem blockDomainLength_double_halve (L K : ℕ) (α h : ℝ) :
    blockDomainLength (2 * L) K α (h / 2) = blockDomainLength L K α h := by
  simp only [blockDomainLength]; push_cast; ring

/-- Global integer index $g = b(K + 1) + r \in \{0, \dots, L(K + 1) - 1\}$ of a cell `(b, r)` on
`BlockGrid L K`. -/
def blockGlobalIdx {L K : ℕ} (p : BlockGrid L K) : ℕ :=
  p.1.1 * (K + 1) + p.2.1

theorem blockGlobalIdx_def {L K : ℕ} (p : BlockGrid L K) :
    blockGlobalIdx p = p.1.1 * (K + 1) + p.2.1 := by rfl

theorem blockGlobalIdx_lt {L K : ℕ} (p : BlockGrid L K) :
    blockGlobalIdx p < L * (K + 1) := by
  have hb : p.1.1 + 1 ≤ L := p.1.2
  have hr : p.2.1 < K + 1 := p.2.2
  calc
    p.1.1 * (K + 1) + p.2.1 < p.1.1 * (K + 1) + (K + 1) := by omega
    _ = (p.1.1 + 1) * (K + 1) := by ring
    _ ≤ L * (K + 1) := Nat.mul_le_mul_right (K + 1) hb

/-- Equivalence between `BlockGrid L K` and `Fin (L * (K + 1))` via `blockGlobalIdx`. -/
def blockGridEquivFin (L K : ℕ) : BlockGrid L K ≃ Fin (L * (K + 1)) where
  toFun p := ⟨blockGlobalIdx p, blockGlobalIdx_lt p⟩
  invFun m :=
    (⟨m.1 / (K + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).2 m.2⟩,
      ⟨m.1 % (K + 1), Nat.mod_lt m.1 (Nat.succ_pos K)⟩)
  left_inv p := by
    rcases p with ⟨⟨b, hb⟩, ⟨r, hr⟩⟩
    ext <;> dsimp [blockGlobalIdx]
    · rw [Nat.mul_comm b (K + 1), Nat.mul_add_div (Nat.succ_pos K), Nat.div_eq_of_lt hr, add_zero]
    · rw [Nat.mul_comm b (K + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  right_inv m := by
    ext
    dsimp [blockGlobalIdx]
    rw [Nat.mul_comm (m.1 / (K + 1)) (K + 1)]
    exact Nat.div_add_mod m.1 (K + 1)

/-- Periodic right-neighbor cell `(b, r) ↦ succ(b, r)` on `BlockGrid L K`. -/
def blockSucc {L K : ℕ} (p : BlockGrid L K) : BlockGrid L K :=
  if h : p.2.1 + 1 < K + 1 then
    (p.1, ⟨p.2.1 + 1, h⟩)
  else
    have hL : 0 < L := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 p.1)
    (⟨(p.1.1 + 1) % L, Nat.mod_lt _ hL⟩, ⟨0, Nat.succ_pos K⟩)

/-- Periodic left-neighbor cell `(b, r) ↦ pred(b, r)` on `BlockGrid L K`. -/
def blockPred {L K : ℕ} (p : BlockGrid L K) : BlockGrid L K :=
  if h : 0 < p.2.1 then
    (p.1, ⟨p.2.1 - 1, by omega⟩)
  else
    have hL : 0 < L := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 p.1)
    (⟨(p.1.1 + L - 1) % L, Nat.mod_lt _ hL⟩, ⟨K, Nat.lt_succ_self K⟩)

theorem blockSucc_def {L K : ℕ} (p : BlockGrid L K) :
    blockSucc p =
      if h : p.2.1 + 1 < K + 1 then
        (p.1, ⟨p.2.1 + 1, h⟩)
      else
        have hL : 0 < L := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 p.1)
        (⟨(p.1.1 + 1) % L, Nat.mod_lt _ hL⟩, ⟨0, Nat.succ_pos K⟩) := by rfl

theorem blockPred_def {L K : ℕ} (p : BlockGrid L K) :
    blockPred p =
      if h : 0 < p.2.1 then
        (p.1, ⟨p.2.1 - 1, by omega⟩)
      else
        have hL : 0 < L := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 p.1)
        (⟨(p.1.1 + L - 1) % L, Nat.mod_lt _ hL⟩, ⟨K, Nat.lt_succ_self K⟩) := by rfl

@[simp]
theorem blockSucc_of_lt {L K : ℕ} (b : Fin L) (r : Fin (K + 1)) (h : r.1 + 1 < K + 1) :
    blockSucc (b, r) = (b, ⟨r.1 + 1, h⟩) := by
  simp [blockSucc, h]

@[simp]
theorem blockSucc_last {L K : ℕ} (b : Fin L) :
    blockSucc (b, ⟨K, Nat.lt_succ_self K⟩) =
      (⟨(b.1 + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 b)⟩,
        0) := by
  simp [blockSucc]

@[simp]
theorem blockPred_of_pos {L K : ℕ} (b : Fin L) (r : Fin (K + 1)) (h : 0 < r.1) :
    blockPred (b, r) = (b, ⟨r.1 - 1, by omega⟩) := by
  simp [blockPred, h]

@[simp]
theorem blockPred_zero {L K : ℕ} (b : Fin L) :
    blockPred (b, (0 : Fin (K + 1))) =
      (⟨(b.1 + L - 1) % L,
          Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 b)⟩,
        ⟨K, Nat.lt_succ_self K⟩) := by
  simp [blockPred]

@[simp]
theorem blockPred_blockSucc {L K : ℕ} (p : BlockGrid L K) :
    blockPred (blockSucc p) = p := by
  rcases p with ⟨⟨b, hb⟩, ⟨r, hr⟩⟩
  have hL : 0 < L := by omega
  by_cases h1 : r + 1 < K + 1
  · simp [blockSucc, blockPred, h1]
  · have hrK : r = K := by omega
    subst hrK
    simp only [blockSucc, Nat.lt_irrefl, ↓reduceDIte, blockPred]
    ext
    · dsimp
      by_cases hb1 : b + 1 = L
      · have hm1 : (b + 1) % L = 0 := by rw [hb1, Nat.mod_self]
        rw [hm1, zero_add]
        have hm2 : L - 1 = b := by omega
        rw [hm2, Nat.mod_eq_of_lt hb]
      · have hlt : b + 1 < L := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have heq : b + 1 + L - 1 = b + L := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    · rfl

@[simp]
theorem blockSucc_blockPred {L K : ℕ} (p : BlockGrid L K) :
    blockSucc (blockPred p) = p := by
  rcases p with ⟨⟨b, hb⟩, ⟨r, hr⟩⟩
  have hL : 0 < L := by omega
  by_cases h1 : 0 < r
  · have h2 : (r - 1) + 1 < K + 1 := by omega
    simp only [blockPred, h1, ↓reduceDIte, blockSucc, h2]
    ext
    · rfl
    · dsimp; omega
  · have hr0 : r = 0 := by omega
    subst hr0
    simp only [blockPred, Nat.lt_irrefl, ↓reduceDIte, blockSucc]
    ext
    · dsimp
      by_cases hb0 : b = 0
      · rw [hb0, zero_add]
        have hlt : L - 1 < L := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have heq : L - 1 + 1 = L := by omega
        rw [heq, Nat.mod_self]
      · have hlt : b - 1 < L := by omega
        have heq : b + L - 1 = (b - 1) + L := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have heq2 : b - 1 + 1 = b := by omega
        rw [heq2, Nat.mod_eq_of_lt hb]
    · rfl

/-- Equivalence `blockSuccEquiv` permuting `BlockGrid L K` by one cell shift to the right. -/
def blockSuccEquiv (L K : ℕ) : BlockGrid L K ≃ BlockGrid L K where
  toFun := blockSucc
  invFun := blockPred
  left_inv := blockPred_blockSucc
  right_inv := blockSucc_blockPred

@[simp]
theorem blockSuccEquiv_apply {L K : ℕ} (p : BlockGrid L K) :
    blockSuccEquiv L K p = blockSucc p := by rfl

@[simp]
theorem blockSuccEquiv_symm_apply {L K : ℕ} (p : BlockGrid L K) :
    (blockSuccEquiv L K).symm p = blockPred p := by rfl

/-- Cell width on `BlockGrid L K`: $\alpha h$ on cut cells (`r.1 = 0`) and $h$ on Cartesian cells
(`r.1 ≠ 0`). -/
def blockCellWidth {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) : ℝ :=
  if p.2.1 = 0 then α * h else h

/-- Left cell interface of cell `p = (b, r)` on `BlockGrid L K` inside $[0, D]$. -/
def blockCellLeftEdge {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) : ℝ :=
  (p.1.1 : ℝ) * ((K : ℝ) + α) * h +
    if p.2.1 = 0 then 0 else (α + (p.2.1 : ℝ) - 1) * h

/-- Right cell interface of cell `p = (b, r)` on `BlockGrid L K` inside $[0, D]$. -/
def blockCellRightEdge {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) : ℝ :=
  blockCellLeftEdge α h p + blockCellWidth α h p

/-- Cell midpoint $x_{b, r}$ of cell `p = (b, r)` on `BlockGrid L K`. -/
noncomputable def blockCellCenter {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) : ℝ :=
  (blockCellLeftEdge α h p + blockCellRightEdge α h p) / 2

/-- Exact cell average $\bar{f}_{b, r} = \frac{1}{h_{b, r}}\int_{x_{b, r - 1/2}}^{x_{b, r + 1/2}}
f(x)\,dx$ on cell `p = (b, r)` of `BlockGrid L K`. -/
noncomputable def blockCellAverage {L K : ℕ} (α h : ℝ) (f : ℝ → ℝ) (p : BlockGrid L K) : ℝ :=
  (blockCellWidth α h p)⁻¹ *
    ∫ x in blockCellLeftEdge α h p..blockCellRightEdge α h p, f x

theorem blockCellWidth_def {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) :
    blockCellWidth α h p = if p.2.1 = 0 then α * h else h := by rfl

theorem blockCellLeftEdge_def {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) :
    blockCellLeftEdge α h p =
      (p.1.1 : ℝ) * ((K : ℝ) + α) * h +
        if p.2.1 = 0 then 0 else (α + (p.2.1 : ℝ) - 1) * h := by rfl

theorem blockCellRightEdge_def {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) :
    blockCellRightEdge α h p = blockCellLeftEdge α h p + blockCellWidth α h p := by rfl

theorem blockCellCenter_def {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) :
    blockCellCenter α h p = (blockCellLeftEdge α h p + blockCellRightEdge α h p) / 2 := by rfl

theorem blockCellAverage_def {L K : ℕ} (α h : ℝ) (f : ℝ → ℝ) (p : BlockGrid L K) :
    blockCellAverage α h f p =
      (blockCellWidth α h p)⁻¹ *
        ∫ x in blockCellLeftEdge α h p..blockCellRightEdge α h p, f x := by rfl

@[simp, grind =]
theorem blockCellRightEdge_sub_blockCellLeftEdge {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) :
    blockCellRightEdge α h p - blockCellLeftEdge α h p = blockCellWidth α h p := by
  simp [blockCellRightEdge]

theorem blockCellWidth_pos {L K : ℕ} {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (p : BlockGrid L K) :
    0 < blockCellWidth α h p := by
  unfold blockCellWidth
  split_ifs <;> positivity

/-- Sum of all cell widths on `BlockGrid L K` equals the physical domain length
`blockDomainLength L K α h = L(K + α)h`. -/
theorem sum_blockCellWidth (L K : ℕ) (α h : ℝ) :
    (∑ p : BlockGrid L K, blockCellWidth α h p) = blockDomainLength L K α h := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b : Fin L, (∑ r : Fin (K + 1), blockCellWidth α h (b, r)) =
      ((K : ℝ) + α) * h := fun b ↦ by
    rw [Fin.sum_univ_succ]
    simp only [blockCellWidth, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    blockDomainLength_def]
  ring

/-- Signed forward center spacing $\Delta x_{b, r}^+ > 0$ from cell `p` to `blockSucc p` on the
periodic `BlockGrid L K`: equals $\frac{1 + \alpha}{2} h$ when `p.2.1 = 0` or `p.2.1 = K`, and $h$
otherwise (`paper.tex:900`). -/
noncomputable def blockCenterSpacing {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) : ℝ :=
  if p.2.1 = K ∨ p.2.1 = 0 then (1 + α) / 2 * h else h

theorem blockCenterSpacing_def {L K : ℕ} (α h : ℝ) (p : BlockGrid L K) :
    blockCenterSpacing α h p = if p.2.1 = K ∨ p.2.1 = 0 then (1 + α) / 2 * h else h := by rfl

theorem blockCenterSpacing_pos {L K : ℕ} {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (p : BlockGrid L K) : 0 < blockCenterSpacing α h p := by
  unfold blockCenterSpacing
  split_ifs <;> nlinarith

/-- Unlimited forward difference slope on `BlockGrid L K` (`paper.tex:818`). -/
noncomputable def blockForwardSlope {L K : ℕ} (α h : ℝ) (S : BlockGrid L K → ℝ)
    (p : BlockGrid L K) : ℝ :=
  (S (blockSucc p) - S p) / blockCenterSpacing α h p

theorem blockForwardSlope_def {L K : ℕ} (α h : ℝ) (S : BlockGrid L K → ℝ)
    (p : BlockGrid L K) :
    blockForwardSlope α h S p = (S (blockSucc p) - S p) / blockCenterSpacing α h p := by rfl

@[simp]
theorem blockForwardSlope_add {L K : ℕ} (α h : ℝ) (U V : BlockGrid L K → ℝ)
    (p : BlockGrid L K) :
    blockForwardSlope α h (U + V) p =
      blockForwardSlope α h U p + blockForwardSlope α h V p := by
  simp only [blockForwardSlope, Pi.add_apply]; ring

@[simp]
theorem blockForwardSlope_smul {L K : ℕ} (α h c : ℝ) (U : BlockGrid L K → ℝ)
    (p : BlockGrid L K) :
    blockForwardSlope α h (c • U) p = c * blockForwardSlope α h U p := by
  simp only [blockForwardSlope, Pi.smul_apply, smul_eq_mul]; ring

/-- Explicit MUSCL flux across the right edge of cell `p` on `BlockGrid L K`. -/
noncomputable def blockMusclFlux {L K : ℕ} (u lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn : BlockGrid L K → ℝ) (p : BlockGrid L K) : ℝ :=
  u * (Sn p + (1 - lam) * slope Sn p * (blockCellWidth α h p / 2))

/-- Implicit Trapezoidal flux across the right edge of cell `p` on `BlockGrid L K`. -/
noncomputable def blockTrapFlux {L K : ℕ} (u α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) : ℝ :=
  (u / 2) * (Sn p + slope Sn p * (blockCellWidth α h p / 2) +
    Snp1 p + slope Snp1 p * (blockCellWidth α h p / 2))

/-- Flux-bounded MUSCL-Trap numerical flux on `BlockGrid L K`: uses Trapezoidal flux on the left
cut-cell edges (`p.2.1 = K`, type `-1`) and right cut-cell edges (`p.2.1 = 0`, type `0`), and
explicit MUSCL flux on all other edges (`paper.tex:397-412`, `731-733`). -/
noncomputable def blockMusclTrapFlux {L K : ℕ} (u lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) : ℝ :=
  if p.2.1 = K ∨ p.2.1 = 0 then blockTrapFlux u α h slope Sn Snp1 p
  else blockMusclFlux u lam α h slope Sn p

/-- Mixed MUSCL-Trap update operator $\Phi(S^n, S^{n+1})$ on `BlockGrid L K`
(`paper.tex:432-435`). -/
noncomputable def blockMusclTrapPhi {L K : ℕ} (u dt lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) : ℝ :=
  Sn p - (dt / blockCellWidth α h p) *
    (blockMusclTrapFlux u lam α h slope Sn Snp1 p -
      blockMusclTrapFlux u lam α h slope Sn Snp1 (blockPred p))

/-- One-step truncation error $L(\bar{s}^n, \bar{s}^{n+1}) = \Phi(\bar{s}^n, \bar{s}^{n+1}) -
\bar{s}^{n+1}$ on `BlockGrid L K` (`paper.tex:438-440`). -/
noncomputable def blockOneStepError {L K : ℕ} (u dt lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) : ℝ :=
  blockMusclTrapPhi u dt lam α h slope Sn Snp1 p - Snp1 p

theorem blockMusclFlux_def {L K : ℕ} (u lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn : BlockGrid L K → ℝ) (p : BlockGrid L K) :
    blockMusclFlux u lam α h slope Sn p =
      u * (Sn p + (1 - lam) * slope Sn p * (blockCellWidth α h p / 2)) := by rfl

theorem blockTrapFlux_def {L K : ℕ} (u α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) :
    blockTrapFlux u α h slope Sn Snp1 p =
      (u / 2) * (Sn p + slope Sn p * (blockCellWidth α h p / 2) +
        Snp1 p + slope Snp1 p * (blockCellWidth α h p / 2)) := by rfl

theorem blockMusclTrapFlux_def {L K : ℕ} (u lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) :
    blockMusclTrapFlux u lam α h slope Sn Snp1 p =
      if p.2.1 = K ∨ p.2.1 = 0 then blockTrapFlux u α h slope Sn Snp1 p
      else blockMusclFlux u lam α h slope Sn p := by rfl

theorem blockMusclTrapPhi_def {L K : ℕ} (u dt lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) :
    blockMusclTrapPhi u dt lam α h slope Sn Snp1 p =
      Sn p - (dt / blockCellWidth α h p) *
        (blockMusclTrapFlux u lam α h slope Sn Snp1 p -
          blockMusclTrapFlux u lam α h slope Sn Snp1 (blockPred p)) := by rfl

theorem blockOneStepError_def {L K : ℕ} (u dt lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) :
    blockOneStepError u dt lam α h slope Sn Snp1 p =
      blockMusclTrapPhi u dt lam α h slope Sn Snp1 p - Snp1 p := by rfl

/-- Additivity of `blockMusclTrapPhi` for additive slope operators (`paper.tex:845-851`). -/
theorem blockMusclTrapPhi_add {L K : ℕ} (u dt lam α h : ℝ)
    {slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ}
    (hslope : ∀ U V p, slope (U + V) p = slope U p + slope V p)
    (U₁ U₂ V₁ V₂ : BlockGrid L K → ℝ) :
    blockMusclTrapPhi u dt lam α h slope (U₁ + U₂) (V₁ + V₂) =
      blockMusclTrapPhi u dt lam α h slope U₁ V₁ +
        blockMusclTrapPhi u dt lam α h slope U₂ V₂ := by
  ext p
  have hF : ∀ q : BlockGrid L K,
      blockMusclTrapFlux u lam α h slope (U₁ + U₂) (V₁ + V₂) q =
        blockMusclTrapFlux u lam α h slope U₁ V₁ q +
          blockMusclTrapFlux u lam α h slope U₂ V₂ q := fun q ↦ by
    unfold blockMusclTrapFlux
    split_ifs
    · simp only [blockTrapFlux, Pi.add_apply, hslope]; ring
    · simp only [blockMusclFlux, Pi.add_apply, hslope]; ring
  simp only [blockMusclTrapPhi_def, hF p, hF (blockPred p), Pi.add_apply]
  ring

/-- Scalar homogeneity of `blockMusclTrapPhi` for homogeneous slope operators. -/
theorem blockMusclTrapPhi_smul {L K : ℕ} (u dt lam α h c : ℝ)
    {slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ}
    (hslope : ∀ a U p, slope (a • U) p = a * slope U p)
    (U V : BlockGrid L K → ℝ) :
    blockMusclTrapPhi u dt lam α h slope (c • U) (c • V) =
      c • blockMusclTrapPhi u dt lam α h slope U V := by
  ext p
  have hF : ∀ q : BlockGrid L K,
      blockMusclTrapFlux u lam α h slope (c • U) (c • V) q =
        c * blockMusclTrapFlux u lam α h slope U V q := fun q ↦ by
    unfold blockMusclTrapFlux
    split_ifs
    · simp only [blockTrapFlux, Pi.smul_apply, smul_eq_mul, hslope]; ring
    · simp only [blockMusclFlux, Pi.smul_apply, smul_eq_mul, hslope]; ring
  simp only [blockMusclTrapPhi_def, hF p, hF (blockPred p), Pi.smul_apply, smul_eq_mul]
  ring

/-- Key Wendroff-White error-propagation identity (`paper.tex:846-851`): if $S^n = \Phi(S^{n-1},
S^n)$ and $E^n = S^n - \bar{w}^n$, then $E^n = \Phi(E^{n-1}, E^n) + L(\bar{w}^{n-1}, \bar{w}^n)$. -/
theorem blockMusclTrap_error_decomp {L K : ℕ} (u dt lam α h : ℝ)
    {slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ}
    (hadd : ∀ U V p, slope (U + V) p = slope U p + slope V p)
    {Sprev Scurr Wprev Wcurr : BlockGrid L K → ℝ}
    (hstep : Scurr = blockMusclTrapPhi u dt lam α h slope Sprev Scurr) :
    Scurr - Wcurr =
      blockMusclTrapPhi u dt lam α h slope (Sprev - Wprev) (Scurr - Wcurr) +
        blockOneStepError u dt lam α h slope Wprev Wcurr := by
  have hsplit_prev : (Sprev - Wprev) + Wprev = Sprev := sub_add_cancel Sprev Wprev
  have hsplit_curr : (Scurr - Wcurr) + Wcurr = Scurr := sub_add_cancel Scurr Wcurr
  have hlin := blockMusclTrapPhi_add u dt lam α h hadd
    (Sprev - Wprev) Wprev (Scurr - Wcurr) Wcurr
  rw [hsplit_prev, hsplit_curr] at hlin
  ext p
  have hp := congr_fun hstep p
  have hlp := congr_fun hlin p
  simp only [Pi.sub_apply, Pi.add_apply, blockOneStepError_def] at hp hlp ⊢
  linarith

/-- Exact discrete periodic mass conservation on `BlockGrid L K` (`paper.tex:389`): total
cell-width-weighted mass of $\Phi(S^n, S^{n+1})$ equals that of $S^n$. -/
theorem sum_blockMusclTrapPhi_conservation {L K : ℕ} {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (u dt lam : ℝ) (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (Sn Snp1 : BlockGrid L K → ℝ) :
    (∑ p : BlockGrid L K,
        blockCellWidth α h p * blockMusclTrapPhi u dt lam α h slope Sn Snp1 p) =
      ∑ p : BlockGrid L K, blockCellWidth α h p * Sn p := by
  have hpoint : ∀ p : BlockGrid L K,
      blockCellWidth α h p * blockMusclTrapPhi u dt lam α h slope Sn Snp1 p =
        blockCellWidth α h p * Sn p -
          dt * (blockMusclTrapFlux u lam α h slope Sn Snp1 p -
            blockMusclTrapFlux u lam α h slope Sn Snp1 (blockPred p)) := fun p ↦ by
    have hw : blockCellWidth α h p ≠ 0 := ne_of_gt (blockCellWidth_pos hα hh p)
    rw [blockMusclTrapPhi_def]
    field_simp
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htel : (∑ p : BlockGrid L K,
      (blockMusclTrapFlux u lam α h slope Sn Snp1 p -
        blockMusclTrapFlux u lam α h slope Sn Snp1 (blockPred p))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hbij : (∑ p : BlockGrid L K,
        blockMusclTrapFlux u lam α h slope Sn Snp1 (blockPred p)) =
          ∑ p : BlockGrid L K, blockMusclTrapFlux u lam α h slope Sn Snp1 p :=
      Equiv.sum_comp (blockSuccEquiv L K).symm
        (fun q ↦ blockMusclTrapFlux u lam α h slope Sn Snp1 q)
    rw [hbij, sub_self]
  rw [htel, mul_zero, sub_zero]

/-- Cell-weighted discrete $L^1$ norm $\sum_{b, r} h_{b, r} |v_{b, r}|$ on `BlockGrid L K`
(`paper.tex:789`). -/
def weightedL1Norm {L K : ℕ} (α h : ℝ) (v : BlockGrid L K → ℝ) : ℝ :=
  ∑ p : BlockGrid L K, blockCellWidth α h p * |v p|

theorem weightedL1Norm_def {L K : ℕ} (α h : ℝ) (v : BlockGrid L K → ℝ) :
    weightedL1Norm α h v = ∑ p : BlockGrid L K, blockCellWidth α h p * |v p| := by rfl

/-- Cell-weighted discrete $L^1$ seminorm bundled as a canonical `Seminorm ℝ (BlockGrid L K → ℝ)`
for $\alpha > 0$ and $h > 0$. -/
noncomputable def weightedL1Seminorm {L K : ℕ} (α h : ℝ) (hα : 0 < α) (hh : 0 < h) :
    Seminorm ℝ (BlockGrid L K → ℝ) where
  toFun := weightedL1Norm α h
  map_zero' := by simp [weightedL1Norm]
  add_le' u v := by
    simp only [weightedL1Norm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hw : 0 ≤ blockCellWidth α h p := le_of_lt (blockCellWidth_pos hα hh p)
    calc
      blockCellWidth α h p * |u p + v p|
          ≤ blockCellWidth α h p * (|u p| + |v p|) :=
            mul_le_mul_of_nonneg_left (abs_add_le (u p) (v p)) hw
      _ = blockCellWidth α h p * |u p| + blockCellWidth α h p * |v p| := mul_add _ _ _
  neg' v := by simp [weightedL1Norm]
  smul' c v := by
    simp only [weightedL1Norm, Real.norm_eq_abs, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
      abs_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring

@[simp]
theorem weightedL1Seminorm_apply {L K : ℕ} (α h : ℝ) (hα : 0 < α) (hh : 0 < h)
    (v : BlockGrid L K → ℝ) :
    weightedL1Seminorm α h hα hh v = weightedL1Norm α h v := by rfl

/-- Pointwise-to-weighted-$L^1$ bound: `weightedL1Norm α h v ≤ blockDomainLength L K α h * ‖v‖`,
with constant depending only on the physical domain length $D = L(K + \alpha)h$. -/
theorem weightedL1Norm_le_domainLength_mul_norm {L K : ℕ} {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (v : BlockGrid L K → ℝ) :
    weightedL1Norm α h v ≤ blockDomainLength L K α h * ‖v‖ := by
  calc
    weightedL1Norm α h v
        ≤ ∑ p : BlockGrid L K, blockCellWidth α h p * ‖v‖ := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v p)
            (le_of_lt (blockCellWidth_pos hα hh p))
    _ = (∑ p : BlockGrid L K, blockCellWidth α h p) * ‖v‖ := (Finset.sum_mul ..).symm
    _ = blockDomainLength L K α h * ‖v‖ := by rw [sum_blockCellWidth]

theorem weightedL1Norm_eq_zero_iff {L K : ℕ} {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (v : BlockGrid L K → ℝ) :
    weightedL1Norm α h v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    ext p
    have hnonneg : ∀ q ∈ Finset.univ, 0 ≤ blockCellWidth α h q * |v q| := fun q _ ↦
      mul_nonneg (le_of_lt (blockCellWidth_pos hα hh q)) (abs_nonneg _)
    have hp := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h0 p (Finset.mem_univ p)
    have hw : blockCellWidth α h p ≠ 0 := ne_of_gt (blockCellWidth_pos hα hh p)
    have habs : |v p| = 0 := (mul_eq_zero.1 hp).resolve_left hw
    exact abs_eq_zero.1 habs
  · rintro rfl
    simp [weightedL1Norm]

end Papers.arxiv_2310_16101
