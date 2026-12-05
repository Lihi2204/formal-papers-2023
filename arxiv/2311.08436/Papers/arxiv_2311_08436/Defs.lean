module

/- Source paper attribution (adapted work):
   Adapted from: Ruth Raistrick, "Dependence of the coarse wiring profile on the choice of
   parameter", arXiv:2311.08436 (v1), https://arxiv.org/abs/2311.08436. Copyright (c) 2023 Ruth
   Raistrick, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.CoarseWiring.Basic
public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Examples
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
import Mathlib.Tactic.Positivity

/-!
# Definitions and Component Graphs for Coarse Wiring Profile Parameter Dependence

This module formalizes the foundational definitions, asymptotic comparison relations, double-
exponential component volume functions, subdivided grid component graphs $X_n$ and $Y_n$, their
disjoint unions $X = \bigsqcup_{n=1}^\infty X_n$ and $Y = \bigsqcup_{n=1}^\infty Y_n$, explicit
embeddings as subgraphs of the $2$-dimensional integer grid $\mathbb{Z}^2$, and infinite evaluation
sets $I_k = \{|V(X_n)| \mid f(n) = k\}$ for studying parameter dependence of the coarse wiring
profile.

## Main declarations

- `Papers.arxiv_2311_08436.NatAsympLE`,
  `Papers.arxiv_2311_08436.NatAsympEquiv`,
  `Papers.arxiv_2311_08436.ENatAsympLE`,
  `Papers.arxiv_2311_08436.ENatAsympEquiv`: coarse asymptotic comparison ($\lesssim$) and
  equivalence ($\simeq$) on $\mathbb{N} \to \mathbb{N}$ and $\mathbb{N} \to \mathbb{N}_\infty$.
- `Papers.arxiv_2311_08436.IsParamFunc`, `Papers.arxiv_2311_08436.paramFunc`,
  `Papers.arxiv_2311_08436.isParamFunc_paramFunc`: surjective parameter functions
  $f : \mathbb{N}_+ \to \mathbb{N}$ with $f(1) = 1$, $2 \le f(n) \le n$, and infinite fibers for
  $n \ne 1$, together with an explicit witness constructed via `Nat.unpair`.
- `Papers.arxiv_2311_08436.twoExpTower`, `Papers.arxiv_2311_08436.volX`,
  `Papers.arxiv_2311_08436.volY`: the double-exponential tower $2^{2^m}$ and component
  vertex counts $\mathrm{vol}_X(n) = (2^{2^{2n}} f(n) + 1) f(n)$ and
  $\mathrm{vol}_Y(n) = (2^{2^{2n+1}} f(n) + 1) f(n)$, with strict monotonicity, pigeonhole,
  quadratic, and summation bounds.
- `Papers.arxiv_2311_08436.subdividedGridGraph`,
  `Papers.arxiv_2311_08436.VertX`, `Papers.arxiv_2311_08436.VertY`,
  `Papers.arxiv_2311_08436.graphXn`, `Papers.arxiv_2311_08436.graphYn`,
  `Papers.arxiv_2311_08436.graphX`, `Papers.arxiv_2311_08436.graphY`:
  subdivided grid components $X_n, Y_n$ and their disjoint unions $X, Y$.
- `Papers.arxiv_2311_08436.intGridSubgraphX`,
  `Papers.arxiv_2311_08436.intGridSubgraphY`,
  `Papers.arxiv_2311_08436.graphXIsoIntGridSubgraph`,
  `Papers.arxiv_2311_08436.graphYIsoIntGridSubgraph`,
  `Papers.arxiv_2311_08436.intGridGraph`, `Papers.arxiv_2311_08436.wiringProfile_eq_of_iso`:
  realizations of $X$ and $Y$ as subgraphs of `intGridGraph 2` and invariance of
  `SimpleGraph.wiringProfile` under graph isomorphism.
- `Papers.arxiv_2311_08436.indexSet`,
  `Papers.arxiv_2311_08436.infinite_indexSet`: the infinite evaluation sets
  $I_k = \{\mathrm{vol}_X(n) \mid f(n) = k\}$ for $k \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2311.08436v1`):
  - Section 1 (`line 63`): `NatAsympLE`, `NatAsympEquiv`, `ENatAsympLE`, `ENatAsympEquiv`.
  - Section 1 (Theorem 1.2, subgraph property): `intGridSubgraphX`, `intGridSubgraphY`,
    `graphXIsoIntGridSubgraph`, `graphYIsoIntGridSubgraph`, `wiringProfile_eq_of_iso`.
  - Section 2, Definition 2.1 (`line 93`): `IsParamFunc`, `paramFunc`, `isParamFunc_paramFunc`.
  - Section 2, Definitions 2.2 & 2.3 (`lines 143–157`): `twoExpTower`, `volX`, `volY`,
    `subdividedGridGraph`, `VertX`, `VertY`, `graphXn`, `graphYn`, `graphX`, `graphY`.
  - Section 2 (`line 159`): `indexSet`, `infinite_indexSet`.
-/

@[expose] public section

namespace Papers.arxiv_2311_08436

/-! ### 1. Coarse Asymptotic Comparison on `ℕ → ℕ` and `ℕ → ℕ∞` -/

section Asymptotics

/-- Coarse asymptotic relation on `ℕ → ℕ`: `NatAsympLE f g` (`f ≲ g`) holds if there exists a
constant `C : ℕ` such that `f n ≤ C * g (C * n) + C` for every `n : ℕ`. -/
def NatAsympLE (f g : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, f n ≤ C * g (C * n) + C

/-- Coarse asymptotic equivalence on `ℕ → ℕ`: `NatAsympEquiv f g` (`f ≃ g`) holds if both
`NatAsympLE f g` and `NatAsympLE g f` hold. -/
def NatAsympEquiv (f g : ℕ → ℕ) : Prop :=
  NatAsympLE f g ∧ NatAsympLE g f

/-- Coarse asymptotic relation on `ℕ → ℕ∞`: `ENatAsympLE f g` (`f ≲ g`) holds if there exists a
constant `C : ℕ` such that `f n ≤ (C : ℕ∞) * g (C * n) + C` for every `n : ℕ`. -/
def ENatAsympLE (f g : ℕ → ℕ∞) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, f n ≤ (C : ℕ∞) * g (C * n) + C

/-- Coarse asymptotic equivalence on `ℕ → ℕ∞`: `ENatAsympEquiv f g` (`f ≃ g`) holds if both
`ENatAsympLE f g` and `ENatAsympLE g f` hold. -/
def ENatAsympEquiv (f g : ℕ → ℕ∞) : Prop :=
  ENatAsympLE f g ∧ ENatAsympLE g f

/-- Definitional unfolding of `NatAsympLE`. -/
theorem natAsympLE_def (f g : ℕ → ℕ) :
    NatAsympLE f g = ∃ C : ℕ, ∀ n : ℕ, f n ≤ C * g (C * n) + C := rfl

@[simp, grind =] theorem natAsympLE_iff {f g : ℕ → ℕ} :
    NatAsympLE f g ↔ ∃ C : ℕ, ∀ n : ℕ, f n ≤ C * g (C * n) + C := Iff.rfl

/-- Definitional unfolding of `NatAsympEquiv`. -/
theorem natAsympEquiv_def (f g : ℕ → ℕ) :
    NatAsympEquiv f g = (NatAsympLE f g ∧ NatAsympLE g f) := rfl

@[simp, grind =] theorem natAsympEquiv_iff {f g : ℕ → ℕ} :
    NatAsympEquiv f g ↔ NatAsympLE f g ∧ NatAsympLE g f := Iff.rfl

/-- Definitional unfolding of `ENatAsympLE`. -/
theorem enatAsympLE_def (f g : ℕ → ℕ∞) :
    ENatAsympLE f g = ∃ C : ℕ, ∀ n : ℕ, f n ≤ (C : ℕ∞) * g (C * n) + C := rfl

@[simp, grind =] theorem enatAsympLE_iff {f g : ℕ → ℕ∞} :
    ENatAsympLE f g ↔ ∃ C : ℕ, ∀ n : ℕ, f n ≤ (C : ℕ∞) * g (C * n) + C := Iff.rfl

/-- Definitional unfolding of `ENatAsympEquiv`. -/
theorem enatAsympEquiv_def (f g : ℕ → ℕ∞) :
    ENatAsympEquiv f g = (ENatAsympLE f g ∧ ENatAsympLE g f) := rfl

@[simp, grind =] theorem enatAsympEquiv_iff {f g : ℕ → ℕ∞} :
    ENatAsympEquiv f g ↔ ENatAsympLE f g ∧ ENatAsympLE g f := Iff.rfl

/-- `NatAsympLE f g` is equivalent to witnessing the bound with a strictly positive constant `C`. -/
theorem natAsympLE_iff_exists_pos {f g : ℕ → ℕ} :
    NatAsympLE f g ↔ ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, f n ≤ C * g (C * n) + C := by
  constructor
  · rintro ⟨C, hC⟩
    rcases Nat.eq_zero_or_pos C with rfl | hpos
    · refine ⟨1, Nat.one_pos, fun n ↦ ?_⟩
      have hn := hC n
      simp only [zero_mul, add_zero, Nat.le_zero] at hn
      simp [hn]
    · exact ⟨C, hpos, hC⟩
  · rintro ⟨C, _, hC⟩
    exact ⟨C, hC⟩

/-- `ENatAsympLE f g` is equivalent to witnessing the bound with a strictly positive constant
`C`. -/
theorem enatAsympLE_iff_exists_pos {f g : ℕ → ℕ∞} :
    ENatAsympLE f g ↔ ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, f n ≤ (C : ℕ∞) * g (C * n) + C := by
  constructor
  · rintro ⟨C, hC⟩
    rcases Nat.eq_zero_or_pos C with rfl | hpos
    · refine ⟨1, Nat.one_pos, fun n ↦ ?_⟩
      have hn := hC n
      simp only [Nat.cast_zero, zero_mul, add_zero, nonpos_iff_eq_zero] at hn
      simp [hn]
    · exact ⟨C, hpos, hC⟩
  · rintro ⟨C, _, hC⟩
    exact ⟨C, hC⟩

/-- Reflexivity of `NatAsympLE`. -/
@[refl]
theorem NatAsympLE.refl (f : ℕ → ℕ) : NatAsympLE f f :=
  ⟨1, fun n ↦ by simp⟩

/-- Transitivity of `NatAsympLE` when the target function is monotone. -/
theorem NatAsympLE.trans_of_monotone {f g h : ℕ → ℕ} (hh : Monotone h)
    (hfg : NatAsympLE f g) (hgh : NatAsympLE g h) : NatAsympLE f h := by
  obtain ⟨C₁, _, h₁⟩ := natAsympLE_iff_exists_pos.mp hfg
  obtain ⟨C₂, _, h₂⟩ := natAsympLE_iff_exists_pos.mp hgh
  let D := C₁ * C₂ + C₁
  refine ⟨D, fun n ↦ ?_⟩
  have harg : C₂ * (C₁ * n) ≤ D * n := by
    calc C₂ * (C₁ * n) = (C₁ * C₂) * n := by ring
      _ ≤ D * n := Nat.mul_le_mul_right n (Nat.le_add_right _ _)
  calc f n ≤ C₁ * g (C₁ * n) + C₁ := h₁ n
    _ ≤ C₁ * (C₂ * h (C₂ * (C₁ * n)) + C₂) + C₁ :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C₁ (h₂ (C₁ * n))) C₁
    _ = (C₁ * C₂) * h (C₂ * (C₁ * n)) + D := by ring
    _ ≤ D * h (D * n) + D :=
        Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_add_right _ _) (hh harg)) D

/-- Reflexivity of `NatAsympEquiv`. -/
@[refl] theorem NatAsympEquiv.refl (f : ℕ → ℕ) : NatAsympEquiv f f :=
  ⟨NatAsympLE.refl f, NatAsympLE.refl f⟩

/-- Symmetry of `NatAsympEquiv`. -/
@[symm] theorem NatAsympEquiv.symm {f g : ℕ → ℕ} (h : NatAsympEquiv f g) : NatAsympEquiv g f :=
  ⟨h.2, h.1⟩

/-- Reflexivity of `ENatAsympLE`. -/
@[refl] theorem ENatAsympLE.refl (f : ℕ → ℕ∞) : ENatAsympLE f f := ⟨1, fun n ↦ by simp⟩

/-- Transitivity of `ENatAsympLE` when the target function is monotone. -/
theorem ENatAsympLE.trans_of_monotone {f g h : ℕ → ℕ∞} (hh : Monotone h)
    (hfg : ENatAsympLE f g) (hgh : ENatAsympLE g h) : ENatAsympLE f h := by
  obtain ⟨C₁, _, h₁⟩ := enatAsympLE_iff_exists_pos.mp hfg
  obtain ⟨C₂, _, h₂⟩ := enatAsympLE_iff_exists_pos.mp hgh
  let D : ℕ := C₁ * C₂ + C₁
  refine ⟨D, fun n ↦ ?_⟩
  have harg : C₂ * (C₁ * n) ≤ D * n := by
    calc C₂ * (C₁ * n) = (C₁ * C₂) * n := by ring
      _ ≤ D * n := Nat.mul_le_mul_right n (Nat.le_add_right _ _)
  have hD : ((C₁ : ℕ∞) * C₂) ≤ D := by exact_mod_cast (Nat.le_add_right (C₁ * C₂) C₁)
  calc f n ≤ (C₁ : ℕ∞) * g (C₁ * n) + C₁ := h₁ n
    _ ≤ (C₁ : ℕ∞) * ((C₂ : ℕ∞) * h (C₂ * (C₁ * n)) + C₂) + C₁ :=
        add_le_add_left (mul_le_mul_right (h₂ (C₁ * n)) _) _
    _ = ((C₁ : ℕ∞) * C₂) * h (C₂ * (C₁ * n)) + ((C₁ : ℕ∞) * C₂ + C₁) := by
        rw [mul_add, mul_assoc, add_assoc]
    _ = ((C₁ : ℕ∞) * C₂) * h (C₂ * (C₁ * n)) + D := by norm_cast
    _ ≤ (D : ℕ∞) * h (D * n) + D := add_le_add_left (mul_le_mul' hD (hh harg)) _

/-- Reflexivity of `ENatAsympEquiv`. -/
@[refl] theorem ENatAsympEquiv.refl (f : ℕ → ℕ∞) : ENatAsympEquiv f f :=
  ⟨ENatAsympLE.refl f, ENatAsympLE.refl f⟩

/-- Symmetry of `ENatAsympEquiv`. -/
@[symm] theorem ENatAsympEquiv.symm {f g : ℕ → ℕ∞} (h : ENatAsympEquiv f g) : ENatAsympEquiv g f :=
  ⟨h.2, h.1⟩

/-- Casting `ℕ → ℕ` functions to `ℕ → ℕ∞` preserves coarse asymptotic comparison. -/
theorem enatAsympLE_natCast_iff {f g : ℕ → ℕ} :
    ENatAsympLE (fun n ↦ (f n : ℕ∞)) (fun n ↦ (g n : ℕ∞)) ↔ NatAsympLE f g := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n ↦ ?_⟩
    have hn : (f n : ℕ∞) ≤ (C : ℕ∞) * (g (C * n) : ℕ∞) + C := hC n
    exact_mod_cast hn
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n ↦ ?_⟩
    change (f n : ℕ∞) ≤ (C : ℕ∞) * (g (C * n) : ℕ∞) + C
    exact_mod_cast hC n

/-- Casting `ℕ → ℕ` functions to `ℕ → ℕ∞` preserves coarse asymptotic equivalence. -/
theorem enatAsympEquiv_natCast_iff {f g : ℕ → ℕ} :
    ENatAsympEquiv (fun n ↦ (f n : ℕ∞)) (fun n ↦ (g n : ℕ∞)) ↔ NatAsympEquiv f g := by
  rw [ENatAsympEquiv, NatAsympEquiv, enatAsympLE_natCast_iff, enatAsympLE_natCast_iff]

/-- For finite-valued `ℕ → ℕ∞` functions, `ENatAsympLE` agrees with `NatAsympLE` on `ENat.toNat`. -/
theorem enatAsympLE_toNat_iff {f g : ℕ → ℕ∞} (hf : ∀ n, f n ≠ ⊤) (hg : ∀ n, g n ≠ ⊤) :
    ENatAsympLE f g ↔ NatAsympLE (fun n ↦ (f n).toNat) (fun n ↦ (g n).toNat) := by
  rw [← enatAsympLE_natCast_iff]
  have hfeq : (fun n ↦ ((f n).toNat : ℕ∞)) = f := funext fun n ↦ ENat.natCast_toNat (hf n)
  have hgeq : (fun n ↦ ((g n).toNat : ℕ∞)) = g := funext fun n ↦ ENat.natCast_toNat (hg n)
  rw [hfeq, hgeq]

/-- For finite-valued `ℕ → ℕ∞` functions, `ENatAsympEquiv` agrees with `NatAsympEquiv` on
`ENat.toNat`. -/
theorem enatAsympEquiv_toNat_iff {f g : ℕ → ℕ∞} (hf : ∀ n, f n ≠ ⊤) (hg : ∀ n, g n ≠ ⊤) :
    ENatAsympEquiv f g ↔ NatAsympEquiv (fun n ↦ (f n).toNat) (fun n ↦ (g n).toNat) := by
  rw [ENatAsympEquiv, NatAsympEquiv, enatAsympLE_toNat_iff hf hg, enatAsympLE_toNat_iff hg hf]

end Asymptotics

/-! ### 2. Parameter Functions -/

section ParameterFunctions

/-- A function `f : ℕ+ → ℕ` satisfies the parameter-function conditions if its image covers all
positive integers `k ≥ 1`, `f 1 = 1`, and for every `n ≠ 1`, the fiber `f ⁻¹' {n}` is infinite and
`2 ≤ f n ≤ n`. -/
def IsParamFunc (f : ℕ+ → ℕ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ+, f n = k) ∧
    f 1 = 1 ∧
    ∀ n : ℕ+, n ≠ 1 → (f ⁻¹' {(n : ℕ)}).Infinite ∧ 2 ≤ f n ∧ f n ≤ (n : ℕ)

/-- Definitional unfolding of `IsParamFunc`. -/
theorem isParamFunc_def (f : ℕ+ → ℕ) :
    IsParamFunc f =
      ((∀ k : ℕ, 1 ≤ k → ∃ n : ℕ+, f n = k) ∧
        f 1 = 1 ∧
        ∀ n : ℕ+, n ≠ 1 → (f ⁻¹' {(n : ℕ)}).Infinite ∧ 2 ≤ f n ∧ f n ≤ (n : ℕ)) := rfl

@[simp, grind =]
theorem isParamFunc_iff {f : ℕ+ → ℕ} :
    IsParamFunc f ↔
      (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ+, f n = k) ∧
        f 1 = 1 ∧
        ∀ n : ℕ+, n ≠ 1 → (f ⁻¹' {(n : ℕ)}).Infinite ∧ 2 ≤ f n ∧ f n ≤ (n : ℕ) := Iff.rfl

/-- Every positive integer `k ≥ 1` lies in the range of a parameter function `f`. -/
theorem IsParamFunc.surjective_pos {f : ℕ+ → ℕ} (hf : IsParamFunc f) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ+, f n = k := hf.1 k hk

/-- A parameter function maps `1` to `1`. -/
theorem IsParamFunc.apply_one {f : ℕ+ → ℕ} (hf : IsParamFunc f) : f 1 = 1 := hf.2.1

/-- For `n ≠ 1`, a parameter function satisfies `2 ≤ f n`. -/
theorem IsParamFunc.two_le_of_ne_one {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+} (hn : n ≠ 1) :
    2 ≤ f n := (hf.2.2 n hn).2.1

/-- Every value of a parameter function is at least `1`. -/
theorem IsParamFunc.one_le {f : ℕ+ → ℕ} (hf : IsParamFunc f) (n : ℕ+) : 1 ≤ f n := by
  by_cases hn : n = 1
  · subst hn; rw [hf.apply_one]
  · have h2 := hf.two_le_of_ne_one hn; omega

/-- Every value of a parameter function is positive. -/
theorem IsParamFunc.pos {f : ℕ+ → ℕ} (hf : IsParamFunc f) (n : ℕ+) : 0 < f n := hf.one_le n

/-- Every value `f n` of a parameter function satisfies `f n ≤ n`. -/
theorem IsParamFunc.le_val {f : ℕ+ → ℕ} (hf : IsParamFunc f) (n : ℕ+) : f n ≤ (n : ℕ) := by
  by_cases hn : n = 1
  · subst hn; rw [hf.apply_one]; rfl
  · exact (hf.2.2 n hn).2.2

/-- Characterization of `2 ≤ f n` by `n ≠ 1` for a parameter function `f`. -/
theorem IsParamFunc.two_le_iff_ne_one {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+} :
    2 ≤ f n ↔ n ≠ 1 := by
  refine ⟨fun h2 hn ↦ ?_, hf.two_le_of_ne_one⟩
  subst hn
  rw [hf.apply_one] at h2
  omega

/-- Every integer `k ≥ 2` has an infinite preimage under a parameter function `f`. -/
theorem IsParamFunc.infinite_preimage_of_two_le {f : ℕ+ → ℕ} (hf : IsParamFunc f) {k : ℕ}
    (hk : 2 ≤ k) : (f ⁻¹' {k}).Infinite := by
  let kP : ℕ+ := ⟨k, by omega⟩
  have hk1 : kP ≠ 1 := by
    intro h
    have hv : (kP : ℕ) = 1 := congrArg PNat.val h
    change k = 1 at hv
    omega
  exact (hf.2.2 kP hk1).1

/-- Explicit canonical parameter function `paramFunc : ℕ+ → ℕ`, sending `1` to `1` and `n ≥ 2` to
`(Nat.unpair (n - 2)).1 + 2`. -/
def paramFunc (n : ℕ+) : ℕ :=
  if (n : ℕ) = 1 then 1 else (Nat.unpair ((n : ℕ) - 2)).1 + 2

/-- Definitional unfolding of `paramFunc`. -/
theorem paramFunc_def (n : ℕ+) :
    paramFunc n = if (n : ℕ) = 1 then 1 else (Nat.unpair ((n : ℕ) - 2)).1 + 2 := rfl

@[simp, grind =]
theorem paramFunc_one : paramFunc 1 = 1 := rfl

/-- Evaluation of `paramFunc` at `n ≠ 1`. -/
theorem paramFunc_of_ne_one {n : ℕ+} (hn : n ≠ 1) :
    paramFunc n = (Nat.unpair ((n : ℕ) - 2)).1 + 2 := by
  have hne : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.eq h)
  simp [paramFunc_def, hne]

/-- The canonical function `paramFunc` satisfies `IsParamFunc`. -/
theorem isParamFunc_paramFunc : IsParamFunc paramFunc := by
  refine ⟨?_, paramFunc_one, ?_⟩
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact ⟨1, paramFunc_one⟩
    · let m : ℕ+ := ⟨Nat.pair (k - 2) 0 + 2, by positivity⟩
      refine ⟨m, ?_⟩
      have hm1 : m ≠ 1 := by
        intro h
        have hv : (m : ℕ) = 1 := congrArg PNat.val h
        change Nat.pair (k - 2) 0 + 2 = 1 at hv
        omega
      rw [paramFunc_of_ne_one hm1]
      change (Nat.unpair (Nat.pair (k - 2) 0 + 2 - 2)).1 + 2 = k
      rw [Nat.add_sub_cancel, Nat.unpair_pair]
      omega
  · intro n hn
    have hn2 : 2 ≤ (n : ℕ) := by
      have hpos := n.pos
      have hne : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.eq h)
      omega
    refine ⟨?_, ?_, ?_⟩
    · let g : ℕ → ℕ+ := fun t ↦ ⟨Nat.pair ((n : ℕ) - 2) t + 2, by positivity⟩
      have hg_inj : Function.Injective g := by
        intro a b hab
        have hv : Nat.pair ((n : ℕ) - 2) a + 2 = Nat.pair ((n : ℕ) - 2) b + 2 :=
          congrArg PNat.val hab
        have hp : Nat.pair ((n : ℕ) - 2) a = Nat.pair ((n : ℕ) - 2) b := by omega
        have hu := congrArg Prod.snd (congrArg Nat.unpair hp)
        simpa only [Nat.unpair_pair] using hu
      have hg_mem : ∀ t : ℕ, g t ∈ paramFunc ⁻¹' {(n : ℕ)} := by
        intro t
        have hg1 : g t ≠ 1 := by
          intro h
          have hv : (g t : ℕ) = 1 := congrArg PNat.val h
          change Nat.pair ((n : ℕ) - 2) t + 2 = 1 at hv
          omega
        simp only [Set.mem_preimage, Set.mem_singleton_iff, paramFunc_of_ne_one hg1]
        change (Nat.unpair (Nat.pair ((n : ℕ) - 2) t + 2 - 2)).1 + 2 = (n : ℕ)
        rw [Nat.add_sub_cancel, Nat.unpair_pair]
        omega
      exact Set.infinite_of_injective_forall_mem hg_inj hg_mem
    · rw [paramFunc_of_ne_one hn]; omega
    · rw [paramFunc_of_ne_one hn]
      have hle : (Nat.unpair ((n : ℕ) - 2)).1 ≤ (n : ℕ) - 2 := Nat.unpair_left_le _
      omega

end ParameterFunctions

/-! ### 3. Double-Exponential Tower and Component Volumes -/

section Volumes

/-- Double-exponential tower `twoExpTower m = 2 ^ (2 ^ m)`. -/
def twoExpTower (m : ℕ) : ℕ := 2 ^ (2 ^ m)

/-- Definitional unfolding of `twoExpTower`. -/
theorem twoExpTower_def (m : ℕ) : twoExpTower m = 2 ^ (2 ^ m) := rfl

@[simp] theorem twoExpTower_zero : twoExpTower 0 = 2 := rfl

/-- Positivity of `twoExpTower m`. -/
theorem twoExpTower_pos (m : ℕ) : 0 < twoExpTower m := by rw [twoExpTower_def]; positivity

/-- Every value of `twoExpTower` is at least `1`. -/
theorem one_le_twoExpTower (m : ℕ) : 1 ≤ twoExpTower m := twoExpTower_pos m

/-- Every value of `twoExpTower` is at least `2`. -/
theorem two_le_twoExpTower (m : ℕ) : 2 ≤ twoExpTower m := by
  rw [twoExpTower_def]
  exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) Nat.one_le_two_pow)

/-- Squaring step for `twoExpTower`: `twoExpTower (m + 1) = twoExpTower m * twoExpTower m`. -/
theorem twoExpTower_succ (m : ℕ) : twoExpTower (m + 1) = twoExpTower m * twoExpTower m := by
  rw [twoExpTower_def, twoExpTower_def, pow_succ, mul_two, pow_add]

/-- Strict monotonicity of `twoExpTower`. -/
theorem twoExpTower_strictMono : StrictMono twoExpTower := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [twoExpTower_succ]
  have hge2 := two_le_twoExpTower m
  nlinarith

/-- Monotonicity of `twoExpTower`. -/
theorem twoExpTower_mono : Monotone twoExpTower := twoExpTower_strictMono.monotone

/-- Component vertex count `volX f n = (2 ^ (2 ^ (2 * n)) * f n + 1) * f n` of $X_n$. -/
def volX (f : ℕ+ → ℕ) (n : ℕ+) : ℕ := (twoExpTower (2 * (n : ℕ)) * f n + 1) * f n

/-- Definitional unfolding of `volX`. -/
theorem volX_def (f : ℕ+ → ℕ) (n : ℕ+) :
    volX f n = (twoExpTower (2 * (n : ℕ)) * f n + 1) * f n := rfl

/-- Component vertex count `volY f n = (2 ^ (2 ^ (2 * n + 1)) * f n + 1) * f n` of $Y_n$. -/
def volY (f : ℕ+ → ℕ) (n : ℕ+) : ℕ := (twoExpTower (2 * (n : ℕ) + 1) * f n + 1) * f n

/-- Definitional unfolding of `volY`. -/
theorem volY_def (f : ℕ+ → ℕ) (n : ℕ+) :
    volY f n = (twoExpTower (2 * (n : ℕ) + 1) * f n + 1) * f n := rfl

private lemma three_mul_lt_two_pow_two_mul_sub_one {m : ℕ} (hm : 3 ≤ m) :
    3 * m < 2 ^ (2 * m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hexp : 2 * (k + 1 + 3) - 1 = (2 * (k + 3) - 1) + 2 := by omega
    rw [hexp, pow_add]
    have ih' := ih (by omega)
    nlinarith

/-- For every `m ≥ 1`, `m ^ 3 < twoExpTower (2 * m - 1)`. -/
theorem cube_lt_twoExpTower_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    m ^ 3 < twoExpTower (2 * m - 1) := by
  by_cases hm3 : m < 3
  · interval_cases m <;> decide
  · push Not at hm3
    have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
    have h1 : m ^ 3 < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left hm2 (by decide)
    have h2 : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
    have h3 : 2 ^ (3 * m) < 2 ^ (2 ^ (2 * m - 1)) :=
      Nat.pow_lt_pow_right (by decide) (three_mul_lt_two_pow_two_mul_sub_one hm3)
    rw [twoExpTower_def]
    omega

/-- For every `m ≥ 1`, `m ^ 2 < twoExpTower (2 * m)`. -/
theorem sq_lt_twoExpTower_two_mul {m : ℕ} (hm : 1 ≤ m) :
    m ^ 2 < twoExpTower (2 * m) := by
  have hcube := cube_lt_twoExpTower_two_mul_sub_one hm
  have hsq : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by decide)
  have hmon : twoExpTower (2 * m - 1) < twoExpTower (2 * m) :=
    twoExpTower_strictMono (by omega)
  omega

/-- For a parameter function `f`, `volX f n` is strictly bounded by `twoExpTower (2 * m)` whenever
`n < m`. -/
theorem volX_lt_twoExpTower_of_lt {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n m : ℕ+} (hnm : n < m) :
    volX f n < twoExpTower (2 * (m : ℕ)) := by
  have hfn : f n ≤ (n : ℕ) := hf.le_val n
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  have hsq : (n : ℕ) ^ 2 + 1 ≤ twoExpTower (2 * (n : ℕ)) := by
    have := sq_lt_twoExpTower_two_mul hn1; omega
  have htower : twoExpTower (2 * (n : ℕ) + 1) ≤ twoExpTower (2 * (m : ℕ)) := by
    apply twoExpTower_mono
    have hlt : (n : ℕ) < (m : ℕ) := hnm
    omega
  have hvol : volX f n ≤ (twoExpTower (2 * (n : ℕ)) * (n : ℕ) + 1) * (n : ℕ) := by
    rw [volX_def]
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hfn) 1) hfn
  have hstep : (twoExpTower (2 * (n : ℕ)) * (n : ℕ) + 1) * (n : ℕ) <
      twoExpTower (2 * (n : ℕ) + 1) := by
    rw [twoExpTower_succ]
    have htpos : (n : ℕ) < twoExpTower (2 * (n : ℕ)) := by
      have : (n : ℕ) ≤ (n : ℕ) ^ 2 := by nlinarith
      omega
    nlinarith
  exact lt_of_le_of_lt hvol (lt_of_lt_of_le hstep htower)

/-- Strict monotonicity of `volX f` when `f` is a parameter function. -/
theorem volX_strictMono {f : ℕ+ → ℕ} (hf : IsParamFunc f) : StrictMono (volX f) := by
  intro n m hnm
  have h1 : volX f n < twoExpTower (2 * (m : ℕ)) := volX_lt_twoExpTower_of_lt hf hnm
  have hfm : 1 ≤ f m := hf.one_le m
  have h2 : twoExpTower (2 * (m : ℕ)) < volX f m := by
    rw [volX_def]
    calc twoExpTower (2 * (m : ℕ))
        < (twoExpTower (2 * (m : ℕ)) * 1 + 1) * 1 := by omega
      _ ≤ (twoExpTower (2 * (m : ℕ)) * f m + 1) * f m :=
          Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hfm) 1) hfm
  exact lt_trans h1 h2

/-- Injectivity of `volX f` when `f` is a parameter function. -/
theorem volX_injective {f : ℕ+ → ℕ} (hf : IsParamFunc f) : Function.Injective (volX f) :=
  (volX_strictMono hf).injective

/-- Pigeonhole arithmetic inequality for lower-bounding `(f n - 1)`-wirings: whenever `m < n`,
`(f n - 1) * volY f m < volX f n`. -/
theorem pred_mul_volY_lt_volX {f : ℕ+ → ℕ} (hf : IsParamFunc f) {m n : ℕ+} (hmn : m < n) :
    (f n - 1) * volY f m < volX f n := by
  by_cases hfn1 : f n ≤ 1
  · have hsub : f n - 1 = 0 := by omega
    rw [hsub, zero_mul, volX_def]
    have hfn_pos : 0 < f n := hf.pos n
    positivity
  · push Not at hfn1
    have hfn2 : 2 ≤ f n := hfn1
    have hfm : f m ≤ (m : ℕ) := hf.le_val m
    have hm1 : 1 ≤ (m : ℕ) := m.pos
    have hmn_nat : (m : ℕ) + 1 ≤ (n : ℕ) := hmn
    have htower_le : 2 * (m : ℕ) + 2 ≤ 2 * (n : ℕ) := by omega
    have hT : twoExpTower (2 * (m : ℕ) + 1) * twoExpTower (2 * (m : ℕ) + 1) ≤
        twoExpTower (2 * (n : ℕ)) := by
      rw [← twoExpTower_succ]
      exact twoExpTower_mono htower_le
    have hm_sq : (m : ℕ) ^ 2 + 1 < twoExpTower (2 * (m : ℕ) + 1) := by
      have hsq : (m : ℕ) ^ 2 + 1 ≤ twoExpTower (2 * (m : ℕ)) := sq_lt_twoExpTower_two_mul hm1
      have ht2 := two_le_twoExpTower (2 * (m : ℕ))
      rw [twoExpTower_succ]
      nlinarith
    have hvolY : volY f m ≤ twoExpTower (2 * (m : ℕ) + 1) * ((m : ℕ) ^ 2 + 1) := by
      rw [volY_def]
      have hfm2 : f m * f m ≤ (m : ℕ) ^ 2 := by nlinarith
      have hfm_le_t : f m ≤ twoExpTower (2 * (m : ℕ) + 1) := by
        have : (m : ℕ) ≤ (m : ℕ) ^ 2 + 1 := by nlinarith
        omega
      nlinarith
    have hprod : volY f m < twoExpTower (2 * (n : ℕ)) := by nlinarith
    have hfn_sub : f n - 1 < f n * f n := by
      have : f n - 1 < f n := by omega
      have : f n ≤ f n * f n := Nat.le_mul_self (f n)
      omega
    rw [volX_def]
    nlinarith

/-- Natural-number quadratic upper bound on `volX f n`:
`(volX f n) ^ 2 ≤ twoExpTower (2 * n + 1) * (f n * (f n + 1)) ^ 2`. -/
theorem sq_volX_le_twoExpTower_mul (f : ℕ+ → ℕ) (n : ℕ+) :
    (volX f n) ^ 2 ≤ twoExpTower (2 * (n : ℕ) + 1) * (f n * (f n + 1)) ^ 2 := by
  have hlin : volX f n ≤ twoExpTower (2 * (n : ℕ)) * (f n * (f n + 1)) := by
    rw [volX_def]
    have ht : 1 ≤ twoExpTower (2 * (n : ℕ)) := one_le_twoExpTower _
    nlinarith
  calc (volX f n) ^ 2 ≤ (twoExpTower (2 * (n : ℕ)) * (f n * (f n + 1))) ^ 2 :=
        Nat.pow_le_pow_left hlin 2
    _ = (twoExpTower (2 * (n : ℕ)) * twoExpTower (2 * (n : ℕ))) * (f n * (f n + 1)) ^ 2 := by ring
    _ = twoExpTower (2 * (n : ℕ) + 1) * (f n * (f n + 1)) ^ 2 := by rw [twoExpTower_succ]

/-- Real division form of the quadratic lower bound on `twoExpTower (2 * n + 1)`:
`((volX f n : ℝ) / (f n * (f n + 1))) ^ 2 ≤ twoExpTower (2 * n + 1)`. -/
theorem real_div_sq_volX_le_twoExpTower {f : ℕ+ → ℕ} {n : ℕ+} (hfn : 1 ≤ f n) :
    ((volX f n : ℝ) / ((f n : ℝ) * ((f n : ℝ) + 1))) ^ 2 ≤
      (twoExpTower (2 * (n : ℕ) + 1) : ℝ) := by
  have hden_pos : (0 : ℝ) < (f n : ℝ) * ((f n : ℝ) + 1) := by positivity
  rw [div_pow, div_le_iff₀ (pow_pos hden_pos 2)]
  exact_mod_cast sq_volX_le_twoExpTower_mul f n

/-- Summation bound over strictly smaller indices: for `n ≠ 1` and any finite set `S` of indices
`m < n`, `∑ m ∈ S, volY f m ≤ twoExpTower (2 * n)`. -/
theorem sum_volY_le_twoExpTower {f : ℕ+ → ℕ} (hf : IsParamFunc f) {n : ℕ+} (hn : n ≠ 1)
    (S : Finset ℕ+) (hS : ∀ m ∈ S, m < n) :
    ∑ m ∈ S, volY f m ≤ twoExpTower (2 * (n : ℕ)) := by
  have hn2 : 2 ≤ (n : ℕ) := by
    have hpos := n.pos
    have hne : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.eq h)
    omega
  have hsub : S.map ⟨PNat.val, PNat.coe_injective⟩ ⊆ Finset.Ico 1 (n : ℕ) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_Ico.mpr ⟨m.pos, hS m hm⟩
  have hcard : S.card ≤ (n : ℕ) - 1 := by
    calc S.card = (S.map ⟨PNat.val, PNat.coe_injective⟩).card := (Finset.card_map _).symm
      _ ≤ (Finset.Ico 1 (n : ℕ)).card := Finset.card_le_card hsub
      _ = (n : ℕ) - 1 := Nat.card_Ico 1 (n : ℕ)
  let B := (twoExpTower (2 * (n : ℕ) - 1) * ((n : ℕ) - 1) + 1) * ((n : ℕ) - 1)
  have hterm : ∀ m ∈ S, volY f m ≤ B := by
    intro m hm
    have hmn : (m : ℕ) ≤ (n : ℕ) - 1 := by
      have hlt : (m : ℕ) < (n : ℕ) := hS m hm
      omega
    have hfm : f m ≤ (n : ℕ) - 1 := le_trans (hf.le_val m) hmn
    have hexp : 2 * (m : ℕ) + 1 ≤ 2 * (n : ℕ) - 1 := by omega
    have ht : twoExpTower (2 * (m : ℕ) + 1) ≤ twoExpTower (2 * (n : ℕ) - 1) :=
      twoExpTower_mono hexp
    rw [volY_def]
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul ht hfm) 1) hfm
  calc ∑ m ∈ S, volY f m ≤ ∑ _m ∈ S, B := Finset.sum_le_sum hterm
    _ = S.card * B := by simp
    _ ≤ ((n : ℕ) - 1) * B := Nat.mul_le_mul_right B hcard
    _ ≤ twoExpTower (2 * (n : ℕ)) := by
      let k := (n : ℕ) - 1
      have hk1 : 1 ≤ k := by omega
      have hexp_eq : 2 * (n : ℕ) = (2 * (n : ℕ) - 1) + 1 := by omega
      have hk_exp : 2 * (n : ℕ) - 1 = 2 * k + 1 := by omega
      have hcube : k ^ 3 + k ^ 2 < twoExpTower (2 * (n : ℕ) - 1) := by
        have hc : k ^ 3 + 1 ≤ twoExpTower (2 * k - 1) := cube_lt_twoExpTower_two_mul_sub_one hk1
        have hle2k : 2 * k - 1 ≤ 2 * k := by omega
        have ht_le : twoExpTower (2 * k - 1) ≤ twoExpTower (2 * k) := twoExpTower_mono hle2k
        have ht2 := two_le_twoExpTower (2 * k)
        have hk2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk1 (by decide)
        rw [hk_exp, twoExpTower_succ]
        nlinarith
      rw [hexp_eq, twoExpTower_succ]
      dsimp only [B, k]
      nlinarith

end Volumes

/-! ### 4. Component Graphs, Disjoint Unions, Subgraphs of $\mathbb{Z}^2$, and Index Sets -/

section Graphs

/-- Subdivided grid graph on `Fin w × Fin (L * w + 1)`: vertices `(i₁, j₁)` and `(i₂, j₂)` are
adjacent iff either `i₁ = i₂` and `j₁, j₂` differ by `1` (column edges), or `j₁ = j₂`, `L ∣ j₁`,
and `i₁, i₂` differ by `1` (horizontal rung edges at heights divisible by `L`). -/
def subdividedGridGraph (w L : ℕ) : SimpleGraph (Fin w × Fin (L * w + 1)) where
  Adj u v :=
    (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = (v.2 : ℕ) ∨ (v.2 : ℕ) + 1 = (u.2 : ℕ))) ∨
      (u.2 = v.2 ∧ (L ∣ (u.2 : ℕ)) ∧ ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∨ (v.1 : ℕ) + 1 = (u.1 : ℕ)))
  symm := ⟨by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ (⟨hi, hj⟩ | ⟨hj, hdvd, hi⟩)
    · exact Or.inl ⟨hi.symm, hj.symm⟩
    · exact Or.inr ⟨hj.symm, hj ▸ hdvd, hi.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, j⟩ (⟨_, hj⟩ | ⟨_, _, hi⟩) <;> omega⟩

/-- Decidability of adjacency in `subdividedGridGraph w L`. -/
instance instDecidableRelSubdividedGridGraphAdj (w L : ℕ) :
    DecidableRel (subdividedGridGraph w L).Adj :=
  fun u v ↦
    show Decidable
      ((u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = (v.2 : ℕ) ∨ (v.2 : ℕ) + 1 = (u.2 : ℕ))) ∨
        (u.2 = v.2 ∧ (L ∣ (u.2 : ℕ)) ∧
          ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∨ (v.1 : ℕ) + 1 = (u.1 : ℕ)))) from
      inferInstance

@[simp, grind =]
theorem subdividedGridGraph_adj {w L : ℕ} (u v : Fin w × Fin (L * w + 1)) :
    (subdividedGridGraph w L).Adj u v ↔
      (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = (v.2 : ℕ) ∨ (v.2 : ℕ) + 1 = (u.2 : ℕ))) ∨
        (u.2 = v.2 ∧ (L ∣ (u.2 : ℕ)) ∧
          ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∨ (v.1 : ℕ) + 1 = (u.1 : ℕ))) :=
  Iff.rfl

/-- Vertical step adjacency `(i, j) ~ (i, j + 1)` in `subdividedGridGraph w L`. -/
theorem adj_vert_succ {w L : ℕ} (i : Fin w) {j : ℕ} (hj : j + 1 < L * w + 1) :
    (subdividedGridGraph w L).Adj
      (i, ⟨j, Nat.lt_of_succ_lt hj⟩) (i, ⟨j + 1, hj⟩) :=
  Or.inl ⟨rfl, Or.inl rfl⟩

/-- Horizontal rung adjacency `(i, j) ~ (i + 1, j)` in `subdividedGridGraph w L` when `L ∣ j`. -/
theorem adj_horiz_succ {w L : ℕ} {i : ℕ} (hi : i + 1 < w) (j : Fin (L * w + 1))
    (hdvd : L ∣ (j : ℕ)) :
    (subdividedGridGraph w L).Adj
      (⟨i, Nat.lt_of_succ_lt hi⟩, j) (⟨i + 1, hi⟩, j) :=
  Or.inr ⟨rfl, hdvd, Or.inl rfl⟩

private lemma reachable_vert_zero {w L : ℕ} (i : Fin w) :
    ∀ (j : ℕ) (hj : j < L * w + 1),
      (subdividedGridGraph w L).Reachable (i, ⟨0, Nat.succ_pos _⟩) (i, ⟨j, hj⟩)
  | 0, _ => SimpleGraph.Reachable.refl _
  | j + 1, hj =>
    (reachable_vert_zero i j (Nat.lt_of_succ_lt hj)).trans
      (SimpleGraph.Adj.reachable (adj_vert_succ i hj))

private lemma reachable_horiz_zero {w L : ℕ} (hw : 1 ≤ w) :
    ∀ (i : ℕ) (hi : i < w),
      (subdividedGridGraph w L).Reachable
        (⟨0, hw⟩, ⟨0, Nat.succ_pos _⟩) (⟨i, hi⟩, ⟨0, Nat.succ_pos _⟩)
  | 0, _ => SimpleGraph.Reachable.refl _
  | i + 1, hi =>
    (reachable_horiz_zero hw i (Nat.lt_of_succ_lt hi)).trans
      (SimpleGraph.Adj.reachable (adj_horiz_succ hi ⟨0, Nat.succ_pos _⟩ (dvd_zero L)))

/-- When `1 ≤ w`, `subdividedGridGraph w L` is connected. -/
theorem connected_subdividedGridGraph {w L : ℕ} (hw : 1 ≤ w) :
    (subdividedGridGraph w L).Connected := by
  let v₀ : Fin w × Fin (L * w + 1) := (⟨0, hw⟩, ⟨0, Nat.succ_pos _⟩)
  have hreach : ∀ u : Fin w × Fin (L * w + 1), (subdividedGridGraph w L).Reachable v₀ u := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact (reachable_horiz_zero hw i hi).trans (reachable_vert_zero ⟨i, hi⟩ j hj)
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨v₀⟩ }

/-- Vertex type `Fin (f n) × Fin (twoExpTower (2 * n) * f n + 1)` of component $X_n$. -/
abbrev VertX (f : ℕ+ → ℕ) (n : ℕ+) : Type :=
  Fin (f n) × Fin (twoExpTower (2 * (n : ℕ)) * f n + 1)

/-- Vertex type `Fin (f n) × Fin (twoExpTower (2 * n + 1) * f n + 1)` of component $Y_n$. -/
abbrev VertY (f : ℕ+ → ℕ) (n : ℕ+) : Type :=
  Fin (f n) × Fin (twoExpTower (2 * (n : ℕ) + 1) * f n + 1)

/-- Cardinality of `VertX f n` equals `volX f n`. -/
theorem card_vertX (f : ℕ+ → ℕ) (n : ℕ+) : Fintype.card (VertX f n) = volX f n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, volX_def]

/-- Cardinality of `VertY f n` equals `volY f n`. -/
theorem card_vertY (f : ℕ+ → ℕ) (n : ℕ+) : Fintype.card (VertY f n) = volY f n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, volY_def]

/-- The $n$-th component graph $X_n$ with rung spacing $2^{2^{2n}}$. -/
def graphXn (f : ℕ+ → ℕ) (n : ℕ+) : SimpleGraph (VertX f n) :=
  subdividedGridGraph (f n) (twoExpTower (2 * (n : ℕ)))

/-- Definitional unfolding of `graphXn`. -/
theorem graphXn_def (f : ℕ+ → ℕ) (n : ℕ+) :
    graphXn f n = subdividedGridGraph (f n) (twoExpTower (2 * (n : ℕ))) := rfl

/-- Decidability of adjacency in `graphXn f n`. -/
instance instDecidableRelGraphXnAdj (f : ℕ+ → ℕ) (n : ℕ+) : DecidableRel (graphXn f n).Adj :=
  instDecidableRelSubdividedGridGraphAdj _ _

/-- The $n$-th component graph $Y_n$ with rung spacing $2^{2^{2n+1}}$. -/
def graphYn (f : ℕ+ → ℕ) (n : ℕ+) : SimpleGraph (VertY f n) :=
  subdividedGridGraph (f n) (twoExpTower (2 * (n : ℕ) + 1))

/-- Definitional unfolding of `graphYn`. -/
theorem graphYn_def (f : ℕ+ → ℕ) (n : ℕ+) :
    graphYn f n = subdividedGridGraph (f n) (twoExpTower (2 * (n : ℕ) + 1)) := rfl

/-- Decidability of adjacency in `graphYn f n`. -/
instance instDecidableRelGraphYnAdj (f : ℕ+ → ℕ) (n : ℕ+) : DecidableRel (graphYn f n).Adj :=
  instDecidableRelSubdividedGridGraphAdj _ _

/-- Connectedness of `graphXn f n` for any parameter function `f`. -/
theorem connected_graphXn {f : ℕ+ → ℕ} (hf : IsParamFunc f) (n : ℕ+) :
    (graphXn f n).Connected :=
  connected_subdividedGridGraph (hf.one_le n)

/-- Connectedness of `graphYn f n` for any parameter function `f`. -/
theorem connected_graphYn {f : ℕ+ → ℕ} (hf : IsParamFunc f) (n : ℕ+) :
    (graphYn f n).Connected :=
  connected_subdividedGridGraph (hf.one_le n)

/-- Disjoint union (sigma) of an indexed family of simple graphs. -/
def sigmaGraph {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj x y := ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, hadj⟩
    dsimp only at h
    subst h
    exact ⟨rfl, (G i).symm.symm _ _ hadj⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ ⟨h, hadj⟩
    cases h
    exact (G i).loopless.irrefl x hadj⟩

@[simp]
theorem sigmaGraph_adj {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    {i : ι} (u v : V i) :
    (sigmaGraph G).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v :=
  ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

theorem sigmaGraph_adj_fst_eq {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : Σ i, V i} (h : (sigmaGraph G).Adj x y) : x.1 = y.1 :=
  h.1

/-- The disjoint union graph $X = \bigsqcup_{n=1}^\infty X_n$. -/
def graphX (f : ℕ+ → ℕ) : SimpleGraph (Σ n : ℕ+, VertX f n) :=
  sigmaGraph (graphXn f)

/-- Definitional unfolding of `graphX`. -/
theorem graphX_def (f : ℕ+ → ℕ) : graphX f = sigmaGraph (graphXn f) := rfl

/-- The disjoint union graph $Y = \bigsqcup_{n=1}^\infty Y_n$. -/
def graphY (f : ℕ+ → ℕ) : SimpleGraph (Σ n : ℕ+, VertY f n) :=
  sigmaGraph (graphYn f)

/-- Definitional unfolding of `graphY`. -/
theorem graphY_def (f : ℕ+ → ℕ) : graphY f = sigmaGraph (graphYn f) := rfl

/-- Any walk in a disjoint union `sigmaGraph G` stays within a single summand. -/
theorem sigma_walk_fst_eq {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : Σ i, V i} (p : (sigmaGraph G).Walk x y) : x.1 = y.1 := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (sigmaGraph_adj_fst_eq hadj).trans ih

/-- Cumulative horizontal offset `xOffset f n = ∑ m ∈ Ico 1 n, (f m + 2)` placing component $n$
disjointly in $\mathbb{Z}^2$ with a gap of at least $2$ between distinct components. -/
def xOffset (f : ℕ+ → ℕ) (n : ℕ+) : ℤ :=
  ∑ m ∈ Finset.Ico 1 n, ((f m : ℤ) + 2)

/-- Definitional unfolding of `xOffset`. -/
theorem xOffset_def (f : ℕ+ → ℕ) (n : ℕ+) :
    xOffset f n = ∑ m ∈ Finset.Ico 1 n, ((f m : ℤ) + 2) := rfl

/-- Strict separation of horizontal intervals across distinct components: if `m < n`, then
`xOffset f m + f m + 2 ≤ xOffset f n`. -/
theorem xOffset_add_le_of_lt (f : ℕ+ → ℕ) {m n : ℕ+} (hmn : m < n) :
    xOffset f m + (f m : ℤ) + 2 ≤ xOffset f n := by
  have hsub : insert m (Finset.Ico 1 m) ⊆ Finset.Ico 1 n := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_Ico.mpr ⟨k.pos, hmn⟩
    · obtain ⟨h1, hkm⟩ := Finset.mem_Ico.mp hk'
      exact Finset.mem_Ico.mpr ⟨h1, lt_trans hkm hmn⟩
  have hm_not_mem : m ∉ Finset.Ico 1 m := fun h ↦ (Finset.mem_Ico.mp h).2.false
  have hnonneg : ∀ k ∈ Finset.Ico 1 n, k ∉ insert m (Finset.Ico 1 m) →
      (0 : ℤ) ≤ (f k : ℤ) + 2 := fun _ _ _ ↦ by positivity
  calc xOffset f m + (f m : ℤ) + 2
      = ((f m : ℤ) + 2) + ∑ k ∈ Finset.Ico 1 m, ((f k : ℤ) + 2) := by
          rw [xOffset_def]; ring
    _ = ∑ k ∈ insert m (Finset.Ico 1 m), ((f k : ℤ) + 2) :=
          (Finset.sum_insert (f := fun k : ℕ+ ↦ (f k : ℤ) + 2) hm_not_mem).symm
    _ ≤ ∑ k ∈ Finset.Ico 1 n, ((f k : ℤ) + 2) := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = xOffset f n := (xOffset_def f n).symm

/-- Embedding of vertices of $X$ into $\mathbb{Z}^2$ (`Fin 2 → ℤ`). -/
def embedX (f : ℕ+ → ℕ) (x : Σ n : ℕ+, VertX f n) : Fin 2 → ℤ :=
  ![xOffset f x.1 + (x.2.1 : ℤ), (x.2.2 : ℤ)]

/-- Definitional unfolding of `embedX`. -/
theorem embedX_def (f : ℕ+ → ℕ) (x : Σ n : ℕ+, VertX f n) :
    embedX f x = ![xOffset f x.1 + (x.2.1 : ℤ), (x.2.2 : ℤ)] := rfl

/-- Embedding of vertices of $Y$ into $\mathbb{Z}^2$ (`Fin 2 → ℤ`). -/
def embedY (f : ℕ+ → ℕ) (y : Σ n : ℕ+, VertY f n) : Fin 2 → ℤ :=
  ![xOffset f y.1 + (y.2.1 : ℤ), (y.2.2 : ℤ)]

/-- Definitional unfolding of `embedY`. -/
theorem embedY_def (f : ℕ+ → ℕ) (y : Σ n : ℕ+, VertY f n) :
    embedY f y = ![xOffset f y.1 + (y.2.1 : ℤ), (y.2.2 : ℤ)] := rfl

private lemma offset_pair_injective {B : ℕ+ → ℕ} (f : ℕ+ → ℕ) :
    Function.Injective
      (fun x : Σ n : ℕ+, Fin (f n) × Fin (B n) ↦
        (![xOffset f x.1 + (x.2.1 : ℤ), (x.2.2 : ℤ)] : Fin 2 → ℤ)) := by
  rintro ⟨n₁, ⟨i₁, j₁⟩⟩ ⟨n₂, ⟨i₂, j₂⟩⟩ h
  have h0 : xOffset f n₁ + (i₁ : ℤ) = xOffset f n₂ + (i₂ : ℤ) := congrFun h 0
  have h1 : (j₁ : ℤ) = (j₂ : ℤ) := congrFun h 1
  have hn : n₁ = n₂ := by
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · have hsep := xOffset_add_le_of_lt f hlt
      have hi₁ : (i₁ : ℤ) < (f n₁ : ℤ) := Nat.cast_lt.mpr i₁.isLt
      have hi₂ : (0 : ℤ) ≤ (i₂ : ℤ) := Nat.cast_nonneg _
      omega
    · rfl
    · have hsep := xOffset_add_le_of_lt f hgt
      have hi₂ : (i₂ : ℤ) < (f n₂ : ℤ) := Nat.cast_lt.mpr i₂.isLt
      have hi₁ : (0 : ℤ) ≤ (i₁ : ℤ) := Nat.cast_nonneg _
      omega
  subst hn
  have hi_val : (i₁ : ℕ) = (i₂ : ℕ) := Nat.cast_injective (R := ℤ) (add_left_cancel h0)
  have hj_val : (j₁ : ℕ) = (j₂ : ℕ) := Nat.cast_injective (R := ℤ) h1
  have hi_eq : i₁ = i₂ := Fin.ext hi_val
  have hj_eq : j₁ = j₂ := Fin.ext hj_val
  subst hi_eq hj_eq
  rfl

/-- `embedX f` is injective for every `f : ℕ+ → ℕ`. -/
theorem embedX_injective (f : ℕ+ → ℕ) : Function.Injective (embedX f) :=
  offset_pair_injective f

/-- `embedY f` is injective for every `f : ℕ+ → ℕ`. -/
theorem embedY_injective (f : ℕ+ → ℕ) : Function.Injective (embedY f) :=
  offset_pair_injective f

/-- The `d`-dimensional integer grid graph on `Fin d → ℤ`, where two vertices are adjacent iff
their $\ell_1$-distance is `1`. -/
def intGridGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj u v := ∑ i : Fin d, |u i - v i| = 1
  symm := ⟨fun u v h ↦ by
    simpa only [abs_sub_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    simp only [sub_self, abs_zero, Finset.sum_const_zero] at h
    omega⟩

/-- Characterization of adjacency in `intGridGraph d`. -/
theorem intGridGraph_adj_iff_sum_abs_eq_one (d : ℕ) (u v : Fin d → ℤ) :
    (intGridGraph d).Adj u v ↔ ∑ i : Fin d, |u i - v i| = 1 :=
  Iff.rfl

private lemma intGridGraph_adj_of_subdivided {w L : ℕ} (offset : ℤ)
    {u v : Fin w × Fin (L * w + 1)} (hadj : (subdividedGridGraph w L).Adj u v) :
    (intGridGraph 2).Adj
      ![offset + (u.1 : ℤ), (u.2 : ℤ)] ![offset + (v.1 : ℤ), (v.2 : ℤ)] := by
  rw [intGridGraph_adj_iff_sum_abs_eq_one, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hadj with ⟨hi, hj⟩ | ⟨hj, _, hi⟩
  · rw [hi, sub_self, abs_zero, zero_add, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
    rcases hj with hj1 | hj2 <;> omega
  · rw [hj, sub_self, abs_zero, add_zero, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
    rcases hi with hi1 | hi2 <;> omega

/-- Graph homomorphism mapping `graphX f` into the $2$-dimensional integer grid
`intGridGraph 2`. -/
def embedXHom (f : ℕ+ → ℕ) : graphX f →g intGridGraph 2 where
  toFun := embedX f
  map_rel' := by
    rintro ⟨n₁, u⟩ ⟨n₂, v⟩ hadj
    rw [graphX_def] at hadj
    have h := sigmaGraph_adj_fst_eq hadj
    dsimp only at h
    subst h
    have hadj' := (sigmaGraph_adj (graphXn f) u v).mp hadj
    exact intGridGraph_adj_of_subdivided (xOffset f n₁) hadj'

/-- Graph homomorphism mapping `graphY f` into the $2$-dimensional integer grid
`intGridGraph 2`. -/
def embedYHom (f : ℕ+ → ℕ) : graphY f →g intGridGraph 2 where
  toFun := embedY f
  map_rel' := by
    rintro ⟨n₁, u⟩ ⟨n₂, v⟩ hadj
    rw [graphY_def] at hadj
    have h := sigmaGraph_adj_fst_eq hadj
    dsimp only at h
    subst h
    have hadj' := (sigmaGraph_adj (graphYn f) u v).mp hadj
    exact intGridGraph_adj_of_subdivided (xOffset f n₁) hadj'

/-- Realization of $X$ as a subgraph of the $2$-dimensional integer grid
`intGridGraph 2`. -/
def intGridSubgraphX (f : ℕ+ → ℕ) : (intGridGraph 2).Subgraph :=
  (⊤ : (graphX f).Subgraph).map (embedXHom f)

/-- Realization of $Y$ as a subgraph of the $2$-dimensional integer grid
`intGridGraph 2`. -/
def intGridSubgraphY (f : ℕ+ → ℕ) : (intGridGraph 2).Subgraph :=
  (⊤ : (graphY f).Subgraph).map (embedYHom f)

/-- Graph isomorphism between a graph `G` and the image `(⊤ : G.Subgraph).map φ` of an injective
graph homomorphism `φ : G →g G'`. -/
noncomputable def isoMapTopOfInjectiveHom {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (φ : G →g G') (hφ : Function.Injective φ) :
    G ≃g ((⊤ : G.Subgraph).map φ).coe where
  toEquiv := Equiv.ofBijective
    (fun v ↦ ⟨φ v, ⟨v, trivial, rfl⟩⟩)
    ⟨fun a b hab ↦ hφ (congrArg Subtype.val hab),
      by rintro ⟨w, ⟨v, -, rfl⟩⟩; exact ⟨v, rfl⟩⟩
  map_rel_iff' := by
    intro a b
    change ((⊤ : G.Subgraph).map φ).Adj (φ a) (φ b) ↔ G.Adj a b
    simp only [SimpleGraph.Subgraph.map_adj, Relation.Map, SimpleGraph.Subgraph.top_adj]
    refine ⟨?_, fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩
    rintro ⟨u, v, huv, hu, hv⟩
    obtain rfl := hφ hu
    obtain rfl := hφ hv
    exact huv

/-- Graph isomorphism between `graphX f` and the coerced subgraph `(intGridSubgraphX f).coe` of
`intGridGraph 2`. -/
noncomputable def graphXIsoIntGridSubgraph (f : ℕ+ → ℕ) :
    graphX f ≃g (intGridSubgraphX f).coe :=
  isoMapTopOfInjectiveHom (embedXHom f) (embedX_injective f)

/-- Graph isomorphism between `graphY f` and the coerced subgraph `(intGridSubgraphY f).coe` of
`intGridGraph 2`. -/
noncomputable def graphYIsoIntGridSubgraph (f : ℕ+ → ℕ) :
    graphY f ≃g (intGridSubgraphY f).coe :=
  isoMapTopOfInjectiveHom (embedYHom f) (embedY_injective f)

private noncomputable def subgraphMapIsoCoe {V₁ V₂ : Type*} {X₁ : SimpleGraph V₁}
    {X₂ : SimpleGraph V₂} (e : X₁ ≃g X₂) (H : X₁.Subgraph) :
    H.coe ≃g (H.map e.toHom).coe where
  toEquiv := Equiv.ofBijective
    (fun v ↦ ⟨e v.1, ⟨v.1, v.2, rfl⟩⟩)
    ⟨fun a b hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab)),
      by rintro ⟨w, ⟨v, hv, rfl⟩⟩; exact ⟨⟨v, hv⟩, rfl⟩⟩
  map_rel_iff' := by
    intro a b
    change (H.map e.toHom).Adj (e a.1) (e b.1) ↔ H.Adj a.1 b.1
    rw [SimpleGraph.Subgraph.map_adj]
    refine ⟨?_, fun hab ↦ ⟨a.1, b.1, hab, rfl, rfl⟩⟩
    rintro ⟨u, v, huv, hu, hv⟩
    have hua : u = a.1 := e.injective hu
    have hvb : v = b.1 := e.injective hv
    subst hua hvb
    exact huv

private lemma wiringProfile_le_of_iso {V₁ V₂ W₁ W₂ : Type*} {X₁ : SimpleGraph V₁}
    {X₂ : SimpleGraph V₂} {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂}
    (k : ℕ) (eX : X₁ ≃g X₂) (eY : Y₁ ≃g Y₂) (n : ℕ) :
    SimpleGraph.wiringProfile k X₁ Y₁ n ≤ SimpleGraph.wiringProfile k X₂ Y₂ n := by
  refine iSup_le fun H ↦ iSup_le fun hfin ↦ iSup_le fun hcard ↦ ?_
  let H' : X₂.Subgraph := H.map eX.toHom
  have hfin' : H'.verts.Finite := hfin.image eX
  have hcard' : H'.verts.ncard ≤ n := by
    have heq : H'.verts.ncard = H.verts.ncard := Set.ncard_image_of_injective H.verts eX.injective
    exact heq.trans_le hcard
  rw [SimpleGraph.minWiringVolume_iso k (subgraphMapIsoCoe eX H) eY]
  exact le_iSup_of_le H' (le_iSup_of_le hfin' (le_iSup_of_le hcard' le_rfl))

/-- Graph isomorphisms on both domain and codomain preserve `SimpleGraph.wiringProfile`. -/
theorem wiringProfile_eq_of_iso {V₁ V₂ W₁ W₂ : Type*} {X₁ : SimpleGraph V₁}
    {X₂ : SimpleGraph V₂} {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂}
    (k : ℕ) (eX : X₁ ≃g X₂) (eY : Y₁ ≃g Y₂) (n : ℕ) :
    SimpleGraph.wiringProfile k X₁ Y₁ n = SimpleGraph.wiringProfile k X₂ Y₂ n :=
  le_antisymm (wiringProfile_le_of_iso k eX eY n) (wiringProfile_le_of_iso k eX.symm eY.symm n)

/-- The evaluation index set `indexSet f k = {volX f n | f n = k}` ($I_k$). -/
def indexSet (f : ℕ+ → ℕ) (k : ℕ) : Set ℕ :=
  {N : ℕ | ∃ n : ℕ+, f n = k ∧ volX f n = N}

/-- Definitional unfolding of `indexSet`. -/
theorem indexSet_def (f : ℕ+ → ℕ) (k : ℕ) :
    indexSet f k = {N : ℕ | ∃ n : ℕ+, f n = k ∧ volX f n = N} := rfl

@[simp, grind =]
theorem mem_indexSet_iff {f : ℕ+ → ℕ} {k N : ℕ} :
    N ∈ indexSet f k ↔ ∃ n : ℕ+, f n = k ∧ volX f n = N := Iff.rfl

/-- `indexSet f k` equals the image `volX f '' (f ⁻¹' {k})`. -/
theorem indexSet_eq_image (f : ℕ+ → ℕ) (k : ℕ) :
    indexSet f k = volX f '' (f ⁻¹' {k}) := by
  ext N; simp [indexSet]

/-- For every parameter function `f` and every `k ≥ 2`, `indexSet f k` is infinite. -/
theorem infinite_indexSet {f : ℕ+ → ℕ} (hf : IsParamFunc f) {k : ℕ} (hk : 2 ≤ k) :
    (indexSet f k).Infinite := by
  rw [indexSet_eq_image]
  exact (hf.infinite_preimage_of_two_le hk).image (volX_injective hf).injOn

end Graphs

end Papers.arxiv_2311_08436
