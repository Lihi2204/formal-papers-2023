module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo González Robert, Mumtaz Hussain,
   Nikita Shulga, Hiroki Takahasi, "Restricted slowly growing digits for infinite iterated
   function systems", arXiv:2312.17388, https://arxiv.org/abs/2312.17388. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.PNat.Find

import Mathlib.Analysis.PSeries

/-!
# Infinite Iterated Function Systems, Restricted Digit Sets, and Cantor Families

Canonical carriers, regularity classes, symbolic digit sets, convergence exponents, and nested
Cantor interval families for autonomous infinite iterated function systems (iIFSs) on `[0, 1]`.

1. **Finite words and prefix compositions**: right-fold composition `Dynamics.ifsWord` over finite
   words in `ℕ+` and `1`-indexed prefix words `Dynamics.ifsPrefixWord`.
2. **Infinite iterated function systems on `[0, 1]`**: the `Prop` mixin classes
   `Dynamics.IsInfiniteIFS`, `Dynamics.IsXiRegularIFS`, `Dynamics.IsDecayIFS`, and
   `Dynamics.IsBoundedDistortionIFS` formulated strictly via `[0, 1]`-intrinsic calculus
   (`ContDiffOn ℝ 1 _ (Set.Icc 0 1)` and `derivWithin _ (Set.Icc 0 1)`), together with the
   symbolic projection `Dynamics.ifsProj`, attractor `Dynamics.ifsAttractor`, and digit selector
   `Dynamics.ifsDigit`.
3. **Restricted slowly growing digit sets and convergence exponents**: positive-integer set minimum
   `Dynamics.minDigit`, the divergent digit set `Dynamics.divergentDigitSet`, the weighted
   convergence exponent `Dynamics.convergenceExponent`, single-digit growth sets
   `Dynamics.slowlyGrowingDigitSet`, weighted multi-digit product thresholds and sets
   `Dynamics.productThreshold` and `Dynamics.weightedProductDigitSet`, and Hirst's continued
   fraction set `Dynamics.hirstSet` and exponent `Dynamics.hirstExponent`.
4. **Cantor interval families**: level-`n` children `Dynamics.cantorKids`, Cantor limit sets
   `Dynamics.cantorLimitSet`, and the nested interval family class
   `Dynamics.IsCantorIntervalFamily`.

## Main declarations

- **Words & prefixes**: `Dynamics.ifsWord`, `Dynamics.ifsPrefixWord`, `Dynamics.ifsWord_append`,
  `Dynamics.ifsWord_concat`, `Dynamics.ifsPrefixWord_succ_concat`,
  `Dynamics.ifsPrefixWord_succ_cons`, `Dynamics.ifsPrefixWord_congr`.
- **Infinite IFS classes & coding**: `Dynamics.IsInfiniteIFS`, `Dynamics.ifsProj`,
  `Dynamics.ifsAttractor`, `Dynamics.ifsDigit`, `Dynamics.IsXiRegularIFS`, `Dynamics.IsDecayIFS`,
  `Dynamics.IsBoundedDistortionIFS`, `Dynamics.IsInfiniteIFS.congr`,
  `Dynamics.exists_bdp_all_words`.
- **Digit sets & exponents**: `Dynamics.minDigit`, `Dynamics.divergentDigitSet`,
  `Dynamics.convergenceExponent`, `Dynamics.slowlyGrowingDigitSet`, `Dynamics.productThreshold`,
  `Dynamics.weightedProductDigitSet`, `Dynamics.hirstSet`, `Dynamics.hirstExponent`,
  `Dynamics.hirstExponent_le_one`, `Dynamics.hirstExponent_eq_two_mul_convergenceExponent`.
- **Cantor interval families**: `Dynamics.cantorKids`, `Dynamics.cantorLimitSet`,
  `Dynamics.IsCantorIntervalFamily`, `Dynamics.IsCantorIntervalFamily.nonempty_level`,
  `Dynamics.IsCantorIntervalFamily.diam_pos`, `Dynamics.IsCantorIntervalFamily.diam_le_sSup`.

## Source correspondence

In `main.tex`:
- Line 150 (`\N = {1, 2, ...}`, `\N_0 = {0, 1, ...}`): modeled via `ℕ+` and `ℕ`.
- Lines 545–555 (`E(D)`, `\tau(D)`): `Dynamics.hirstSet`, `Dynamics.hirstExponent`.
- Section 1.1, lines 602–621 (`\bff`, `\Pi_{\bff}`, `\Lambda(\bff)`): `Dynamics.ifsWord`,
  `Dynamics.ifsPrefixWord`, `Dynamics.IsInfiniteIFS`, `Dynamics.ifsProj`, `Dynamics.ifsAttractor`.
- Section 1.1, lines 630–661 (`(a_n(x))_{n \geq 1}`, `\boldsymbol{\xi}`-regularity, `d`-decaying,
  BDP): `Dynamics.ifsDigit`, `Dynamics.IsXiRegularIFS`, `Dynamics.IsDecayIFS`,
  `Dynamics.IsBoundedDistortionIFS`.
- Section 1.2, lines 675–725 (`\E(\bff, D)`, `\label{exponent}` `s_0(D; \boldsymbol{\xi})`,
  `\tau(D) = 2 s_0(D; \boldsymbol{\xi})`, `S(\bff, D, \varphi)`, `M(D)`,
  `P_m(\bff, D, \varphi, \overline{t}, \overline{g})`): `Dynamics.minDigit`,
  `Dynamics.divergentDigitSet`, `Dynamics.convergenceExponent`,
  `Dynamics.hirstExponent_eq_two_mul_convergenceExponent`, `Dynamics.slowlyGrowingDigitSet`,
  `Dynamics.productThreshold`, `Dynamics.weightedProductDigitSet`.
- Section 2, lines 1033–1044 (`\calA_n`, `\Des_n(A)`, `\mathbf{A}_{\infty}`):
  `Dynamics.cantorKids`, `Dynamics.cantorLimitSet`, `Dynamics.IsCantorIntervalFamily`.

## Formalization Notes

None.
-/

public section

namespace Dynamics

/-! ### Section 1: Finite Words and Prefix Compositions -/

section Words

/-- Composition `f_{w₁} ∘ ⋯ ∘ f_{wₖ}` of branches `f : ℕ+ → ℝ → ℝ` along a finite word
`w : List ℕ+`, acting as the identity map on `ℝ` for the empty word `[]`. -/
def ifsWord (f : ℕ+ → ℝ → ℝ) (w : List ℕ+) : ℝ → ℝ :=
  fun x ↦ w.foldr f x

/-- Definitional unfolding of `Dynamics.ifsWord`. -/
theorem ifsWord_def (f : ℕ+ → ℝ → ℝ) (w : List ℕ+) :
    ifsWord f w = fun x ↦ w.foldr f x := by
  rfl

/-- Over the empty word, `ifsWord f []` is the identity map `id`. -/
@[simp, grind =]
theorem ifsWord_nil (f : ℕ+ → ℝ → ℝ) : ifsWord f [] = id := by
  rfl

/-- Cons recurrence `ifsWord f (a :: w) x = f a (ifsWord f w x)`. -/
@[simp, grind =]
theorem ifsWord_cons (f : ℕ+ → ℝ → ℝ) (a : ℕ+) (w : List ℕ+) (x : ℝ) :
    ifsWord f (a :: w) x = f a (ifsWord f w x) := by
  rfl

/-- Unapplied cons identity `ifsWord f (a :: w) = f a ∘ ifsWord f w`. -/
theorem ifsWord_cons_comp (f : ℕ+ → ℝ → ℝ) (a : ℕ+) (w : List ℕ+) :
    ifsWord f (a :: w) = f a ∘ ifsWord f w := by
  rfl

/-- On a singleton word `[a]`, `ifsWord f [a]` equals `f a`. -/
@[simp, grind =]
theorem ifsWord_singleton (f : ℕ+ → ℝ → ℝ) (a : ℕ+) : ifsWord f [a] = f a := by
  rfl

/-- Word concatenation evaluates as composition:
`ifsWord f (u ++ v) x = ifsWord f u (ifsWord f v x)`. -/
theorem ifsWord_append (f : ℕ+ → ℝ → ℝ) (u v : List ℕ+) (x : ℝ) :
    ifsWord f (u ++ v) x = ifsWord f u (ifsWord f v x) := by
  exact List.foldr_append

/-- Unapplied word concatenation identity `ifsWord f (u ++ v) = ifsWord f u ∘ ifsWord f v`. -/
theorem ifsWord_append_comp (f : ℕ+ → ℝ → ℝ) (u v : List ℕ+) :
    ifsWord f (u ++ v) = ifsWord f u ∘ ifsWord f v := by
  exact funext (ifsWord_append f u v)

/-- Appending a single letter on the right evaluates `f a` inside `ifsWord f w`. -/
theorem ifsWord_concat (f : ℕ+ → ℝ → ℝ) (w : List ℕ+) (a : ℕ+) (x : ℝ) :
    ifsWord f (w ++ [a]) x = ifsWord f w (f a x) := by
  rw [ifsWord_append, ifsWord_singleton]

/-- If every letter in `w` maps a set `s` into `s`, then `ifsWord f w` maps `s` into `s`. -/
theorem ifsWord_mapsTo {f : ℕ+ → ℝ → ℝ} {w : List ℕ+} {s : Set ℝ}
    (h : ∀ a ∈ w, Set.MapsTo (f a) s s) :
    Set.MapsTo (ifsWord f w) s s := by
  induction w with
  | nil =>
    rw [ifsWord_nil]
    exact Set.mapsTo_id s
  | cons a u ih =>
    intro x hx
    rw [ifsWord_cons]
    exact h a List.mem_cons_self (ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb)) hx)

/-- If two branch families `f` and `g` map `s` into `s` and agree on `s` along `w`, then
`ifsWord f w` and `ifsWord g w` agree on `s`. -/
theorem ifsWord_eqOn {f g : ℕ+ → ℝ → ℝ} {w : List ℕ+} {s : Set ℝ}
    (hf : ∀ a ∈ w, Set.MapsTo (f a) s s) (hfg : ∀ a ∈ w, Set.EqOn (f a) (g a) s) :
    Set.EqOn (ifsWord f w) (ifsWord g w) s := by
  induction w with
  | nil =>
    intro x _
    rfl
  | cons a u ih =>
    intro x hx
    have hu_maps : Set.MapsTo (ifsWord f u) s s :=
      ifsWord_mapsTo fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
    have hu_eq : ifsWord f u x = ifsWord g u x :=
      ih (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
        (fun b hb ↦ hfg b (List.mem_cons_of_mem a hb)) hx
    rw [ifsWord_cons, ifsWord_cons, ← hu_eq]
    exact hfg a List.mem_cons_self (hu_maps hx)

/-- Length-`n` prefix word `[a 1, …, a n]` extracted from a `1`-indexed sequence `a : ℕ+ → ℕ+`. -/
def ifsPrefixWord (a : ℕ+ → ℕ+) (n : ℕ) : List ℕ+ :=
  List.ofFn fun k : Fin n ↦ a ⟨k.1 + 1, Nat.succ_pos k.1⟩

/-- Definitional unfolding of `Dynamics.ifsPrefixWord`. -/
theorem ifsPrefixWord_def (a : ℕ+ → ℕ+) (n : ℕ) :
    ifsPrefixWord a n = List.ofFn fun k : Fin n ↦ a ⟨k.1 + 1, Nat.succ_pos k.1⟩ := by
  rfl

/-- At length `0`, `ifsPrefixWord a 0` is the empty list `[]`. -/
@[simp, grind =]
theorem ifsPrefixWord_zero (a : ℕ+ → ℕ+) : ifsPrefixWord a 0 = [] := by
  simp [ifsPrefixWord_def]

/-- Right-step decomposition `ifsPrefixWord a (n + 1) = ifsPrefixWord a n ++ [a (n + 1)]`. -/
theorem ifsPrefixWord_succ_concat (a : ℕ+ → ℕ+) (n : ℕ) :
    ifsPrefixWord a (n + 1) = ifsPrefixWord a n ++ [a ⟨n + 1, Nat.succ_pos n⟩] := by
  rw [ifsPrefixWord_def, ifsPrefixWord_def, List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.val_castSucc, Fin.val_last]

/-- Left-shift decomposition
`ifsPrefixWord a (n + 1) = a 1 :: ifsPrefixWord (fun k ↦ a (k + 1)) n`. -/
theorem ifsPrefixWord_succ_cons (a : ℕ+ → ℕ+) (n : ℕ) :
    ifsPrefixWord a (n + 1) = a 1 :: ifsPrefixWord (fun k ↦ a (k + 1)) n := by
  rw [ifsPrefixWord_def, ifsPrefixWord_def, List.ofFn_succ, List.cons.injEq]
  refine ⟨congrArg a (Subtype.ext (by simp only [Fin.val_zero, zero_add]; rfl)),
    congrArg List.ofFn (funext fun k ↦ ?_)⟩
  exact congrArg a (Subtype.ext (by simp only [Fin.val_succ]; rfl))

/-- The length of `ifsPrefixWord a n` is `n`. -/
@[simp, grind =]
theorem length_ifsPrefixWord (a : ℕ+ → ℕ+) (n : ℕ) :
    (ifsPrefixWord a n).length = n := by
  simp [ifsPrefixWord_def]

/-- `ifsPrefixWord a n` depends only on `a k` for `k ≤ n`. -/
theorem ifsPrefixWord_congr {a b : ℕ+ → ℕ+} {n : ℕ}
    (h : ∀ k : ℕ+, (k : ℕ) ≤ n → a k = b k) :
    ifsPrefixWord a n = ifsPrefixWord b n := by
  rw [ifsPrefixWord_def, ifsPrefixWord_def]
  congr 1
  ext k
  exact h ⟨k.1 + 1, Nat.succ_pos k.1⟩ (Nat.succ_le_of_lt k.2)

/-- Membership in `ifsPrefixWord a n` characterizes values `a k` with `(k : ℕ) ≤ n`. -/
theorem mem_ifsPrefixWord_iff {a : ℕ+ → ℕ+} {n : ℕ} {d : ℕ+} :
    d ∈ ifsPrefixWord a n ↔ ∃ k : ℕ+, (k : ℕ) ≤ n ∧ a k = d := by
  rw [ifsPrefixWord_def, List.mem_ofFn]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k.1 + 1, Nat.succ_pos k.1⟩, Nat.succ_le_of_lt k.2, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨(k : ℕ) - 1, Nat.sub_one_lt_of_le k.2 hk⟩, ?_⟩
    exact congrArg a (Subtype.ext (Nat.sub_add_cancel k.2))

end Words

/-! ### Section 2: Infinite Iterated Function Systems on `[0, 1]` -/

section InfiniteIFS

/-- An infinite iterated function system (iIFS) `f : ℕ+ → ℝ → ℝ` on `[0, 1]`, consisting of
`C¹([0, 1])` self-maps of `[0, 1]` satisfying the uniform `m`-step contraction property with
nonvanishing derivatives on `[0, 1]` and the open set condition on `(0, 1)`. -/
class IsInfiniteIFS (f : ℕ+ → ℝ → ℝ) : Prop where
  /-- Every branch maps `[0, 1]` into `[0, 1]`. -/
  mapsTo : ∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1)
  /-- Smoothness property: every branch is continuously differentiable (`C¹`) on `[0, 1]`. -/
  contDiffOn : ∀ n : ℕ+, ContDiffOn ℝ 1 (f n) (Set.Icc 0 1)
  /-- Contraction property: there exist `m ∈ ℕ+` and `0 < ρ < 1` such that every `m`-fold branch
  composition has derivative within `[0, 1]` strictly nonzero and bounded in absolute value by `ρ`
  across `[0, 1]`. -/
  contraction :
    ∃ (m : ℕ+) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      ∀ (w : Fin m → ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
        0 < |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ∧
          |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ρ
  /-- Open set condition: images of `(0, 1)` under distinct branches are pairwise disjoint. -/
  osc : Pairwise fun i j : ℕ+ ↦ Disjoint (f i '' Set.Ioo 0 1) (f j '' Set.Ioo 0 1)

/-- Logical characterization of `Dynamics.IsInfiniteIFS` as the conjunction of its axioms. -/
@[grind =]
theorem isInfiniteIFS_iff {f : ℕ+ → ℝ → ℝ} :
    IsInfiniteIFS f ↔
      (∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1)) ∧
        (∀ n : ℕ+, ContDiffOn ℝ 1 (f n) (Set.Icc 0 1)) ∧
        (∃ (m : ℕ+) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
          ∀ (w : Fin m → ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
            0 < |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ∧
              |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ρ) ∧
        Pairwise fun i j : ℕ+ ↦ Disjoint (f i '' Set.Ioo 0 1) (f j '' Set.Ioo 0 1) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- `[0, 1]`-extensionality transfer for `Dynamics.IsInfiniteIFS`: if `f` and `g` agree on
`[0, 1]` for every branch index, then `IsInfiniteIFS f` implies `IsInfiniteIFS g`. -/
theorem IsInfiniteIFS.congr {f g : ℕ+ → ℝ → ℝ} (hf : IsInfiniteIFS f)
    (hfg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1, f n x = g n x) :
    IsInfiniteIFS g where
  mapsTo n x hx := hfg n x hx ▸ hf.mapsTo n hx
  contDiffOn n := (hf.contDiffOn n).congr fun x hx ↦ (hfg n x hx).symm
  contraction := by
    obtain ⟨m, ρ, hρ0, hρ1, hcontr⟩ := hf.contraction
    refine ⟨m, ρ, hρ0, hρ1, fun w x hx ↦ ?_⟩
    have heq : Set.EqOn (ifsWord f (List.ofFn w)) (ifsWord g (List.ofFn w)) (Set.Icc 0 1) :=
      ifsWord_eqOn (fun a _ ↦ hf.mapsTo a) (fun a _ y hy ↦ hfg a y hy)
    rw [← derivWithin_congr heq (heq hx)]
    exact hcontr w x hx
  osc i j hij := by
    dsimp only
    have himg : ∀ k : ℕ+, g k '' Set.Ioo 0 1 = f k '' Set.Ioo 0 1 := fun k ↦
      Set.image_congr fun x hx ↦ (hfg k x (Set.Ioo_subset_Icc_self hx)).symm
    rw [himg i, himg j]
    exact hf.osc hij

/-- Equivalence form of `[0, 1]`-extensionality for `Dynamics.IsInfiniteIFS`. -/
theorem isInfiniteIFS_congr {f g : ℕ+ → ℝ → ℝ}
    (hfg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1, f n x = g n x) :
    IsInfiniteIFS f ↔ IsInfiniteIFS g :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr fun n x hx ↦ (hfg n x hx).symm⟩

/-- Natural symbolic projection `Π_f(a) = lim_{n → ∞} (f_{a₁} ∘ ⋯ ∘ f_{aₙ})(1)` of a digit
sequence `a : ℕ+ → ℕ+` under a branch family `f : ℕ+ → ℝ → ℝ`. -/
noncomputable def ifsProj (f : ℕ+ → ℝ → ℝ) (a : ℕ+ → ℕ+) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦ ifsWord f (ifsPrefixWord a n) 1

/-- Definitional unfolding of `Dynamics.ifsProj`. -/
theorem ifsProj_def (f : ℕ+ → ℝ → ℝ) (a : ℕ+ → ℕ+) :
    ifsProj f a = Filter.limUnder Filter.atTop fun n : ℕ ↦ ifsWord f (ifsPrefixWord a n) 1 := by
  rfl

/-- If `n ↦ ifsWord f (ifsPrefixWord a n) 1` converges to `x`, then `ifsProj f a = x`. -/
theorem ifsProj_eq_of_tendsto {f : ℕ+ → ℝ → ℝ} {a : ℕ+ → ℕ+} {x : ℝ}
    (h : Filter.Tendsto (fun n : ℕ ↦ ifsWord f (ifsPrefixWord a n) 1) Filter.atTop (nhds x)) :
    ifsProj f a = x := by
  rw [ifsProj_def]
  exact h.limUnder_eq

/-- `ifsProj f a` depends only on the values of `f` on `[0, 1]` when `f` maps `[0, 1]` to itself. -/
theorem ifsProj_congr {f g : ℕ+ → ℝ → ℝ}
    (hf : ∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1))
    (hfg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1, f n x = g n x) (a : ℕ+ → ℕ+) :
    ifsProj f a = ifsProj g a := by
  rw [ifsProj_def, ifsProj_def]
  congr 1
  ext n
  exact ifsWord_eqOn (fun b _ ↦ hf b) (fun b _ x hx ↦ hfg b x hx)
    (Set.right_mem_Icc.mpr zero_le_one)

/-- The attractor `Λ(f) = Π_f((ℕ+) ^ (ℕ+))` of a branch family `f : ℕ+ → ℝ → ℝ`. -/
noncomputable def ifsAttractor (f : ℕ+ → ℝ → ℝ) : Set ℝ :=
  Set.range (ifsProj f)

/-- Definitional unfolding of `Dynamics.ifsAttractor`. -/
theorem ifsAttractor_def (f : ℕ+ → ℝ → ℝ) :
    ifsAttractor f = Set.range (ifsProj f) := by
  rfl

/-- Membership characterization `x ∈ ifsAttractor f ↔ ∃ a : ℕ+ → ℕ+, ifsProj f a = x`. -/
@[simp, grind =]
theorem mem_ifsAttractor_iff {f : ℕ+ → ℝ → ℝ} {x : ℝ} :
    x ∈ ifsAttractor f ↔ ∃ a : ℕ+ → ℕ+, ifsProj f a = x := by
  rfl

/-- Every symbolic projection `ifsProj f a` belongs to `ifsAttractor f`. -/
@[grind .]
theorem ifsProj_mem_ifsAttractor (f : ℕ+ → ℝ → ℝ) (a : ℕ+ → ℕ+) :
    ifsProj f a ∈ ifsAttractor f := by
  exact ⟨a, rfl⟩

/-- `ifsAttractor f` is nonempty. -/
theorem ifsAttractor_nonempty (f : ℕ+ → ℝ → ℝ) : (ifsAttractor f).Nonempty :=
  ⟨ifsProj f fun _ ↦ 1, ifsProj_mem_ifsAttractor f _⟩

/-- `ifsAttractor f` depends only on the values of `f` on `[0, 1]` when `f` preserves `[0, 1]`. -/
theorem ifsAttractor_congr {f g : ℕ+ → ℝ → ℝ}
    (hf : ∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1))
    (hfg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1, f n x = g n x) :
    ifsAttractor f = ifsAttractor g := by
  ext x
  simp [ifsProj_congr hf hfg]

/-- Chosen digit sequence `(aₙ(x))_{n ≥ 1}` of `x ∈ ℝ` for `f : ℕ+ → ℝ → ℝ`, satisfying
`Π_f(a(x)) = x` whenever `x ∈ Λ(f)` and defaulting to the constant sequence `1` outside `Λ(f)`. -/
noncomputable def ifsDigit (f : ℕ+ → ℝ → ℝ) (x : ℝ) : ℕ+ → ℕ+ := by
  classical
  exact if hx : x ∈ ifsAttractor f then Classical.choose (mem_ifsAttractor_iff.mp hx) else fun _ ↦ 1

/-- Definitional unfolding of `Dynamics.ifsDigit`. -/
theorem ifsDigit_def (f : ℕ+ → ℝ → ℝ) (x : ℝ) :
    ifsDigit f x =
      @dite _ (x ∈ ifsAttractor f) (Classical.propDecidable _)
        (fun hx ↦ Classical.choose (mem_ifsAttractor_iff.mp hx)) (fun _ ↦ fun _ ↦ 1) := by
  rfl

/-- Right-inverse specification: for `x ∈ ifsAttractor f`, `ifsProj f (ifsDigit f x) = x`. -/
theorem ifsProj_ifsDigit {f : ℕ+ → ℝ → ℝ} {x : ℝ} (hx : x ∈ ifsAttractor f) :
    ifsProj f (ifsDigit f x) = x := by
  simp only [ifsDigit_def, hx, ↓reduceDIte]
  exact Classical.choose_spec (mem_ifsAttractor_iff.mp hx)

/-- Outside `ifsAttractor f`, `ifsDigit f x` defaults to the constant sequence `1`. -/
theorem ifsDigit_of_notMem {f : ℕ+ → ℝ → ℝ} {x : ℝ} (hx : x ∉ ifsAttractor f) :
    ifsDigit f x = fun _ ↦ 1 := by
  simp only [ifsDigit_def, hx, ↓reduceDIte]

/-- Uniqueness characterization: if `ifsProj f a = x` is the unique coding of `x`, then
`ifsDigit f x = a`. -/
theorem ifsDigit_eq_of_unique {f : ℕ+ → ℝ → ℝ} {x : ℝ} {a : ℕ+ → ℕ+}
    (ha : ifsProj f a = x) (huniq : ∀ b : ℕ+ → ℕ+, ifsProj f b = x → b = a) :
    ifsDigit f x = a :=
  huniq (ifsDigit f x) (ifsProj_ifsDigit (mem_ifsAttractor_iff.mpr ⟨a, ha⟩))

/-- A `ξ`-regular infinite iterated function system on `[0, 1]`, whose branch derivatives satisfy
polynomial-type two-sided asymptotic bounds governed by a positive sequence `ξ : ℕ+ → ℝ`. -/
class IsXiRegularIFS (f : ℕ+ → ℝ → ℝ) (ξ : ℕ+ → ℝ) : Prop extends IsInfiniteIFS f where
  /-- Every weight `ξ n` is strictly positive. -/
  xi_pos : ∀ n : ℕ+, 0 < ξ n
  /-- Regularity property: for every `ε > 0`, there exist `c₁, c₂ > 0` such that
  `c₁ / ξₙ ^ (1 + ε) ≤ |(f n)'(x)| ≤ c₂ / ξₙ ^ (1 - ε)` for all `n ∈ ℕ+` and `x ∈ [0, 1]`. -/
  regularity :
    ∀ ε : ℝ, 0 < ε →
      ∃ c₁ > 0, ∃ c₂ > 0,
        ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
          c₁ / (ξ n) ^ (1 + ε) ≤ |derivWithin (f n) (Set.Icc 0 1) x| ∧
            |derivWithin (f n) (Set.Icc 0 1) x| ≤ c₂ / (ξ n) ^ (1 - ε)

/-- Logical characterization of `Dynamics.IsXiRegularIFS`. -/
@[grind =]
theorem isXiRegularIFS_iff {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ} :
    IsXiRegularIFS f ξ ↔
      IsInfiniteIFS f ∧
        (∀ n : ℕ+, 0 < ξ n) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ c₁ > 0, ∃ c₂ > 0,
            ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
              c₁ / (ξ n) ^ (1 + ε) ≤ |derivWithin (f n) (Set.Icc 0 1) x| ∧
                |derivWithin (f n) (Set.Icc 0 1) x| ≤ c₂ / (ξ n) ^ (1 - ε) :=
  ⟨fun h ↦ ⟨h.toIsInfiniteIFS, h.xi_pos, h.regularity⟩,
    fun ⟨h1, h2, h3⟩ ↦ { toIsInfiniteIFS := h1, xi_pos := h2, regularity := h3 }⟩

/-- `[0, 1]`-extensionality transfer for `Dynamics.IsXiRegularIFS`. -/
theorem IsXiRegularIFS.congr {f g : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ} (hf : IsXiRegularIFS f ξ)
    (hfg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1, f n x = g n x) :
    IsXiRegularIFS g ξ where
  toIsInfiniteIFS := hf.toIsInfiniteIFS.congr hfg
  xi_pos := hf.xi_pos
  regularity ε hε := by
    obtain ⟨c₁, hc₁, c₂, hc₂, hreg⟩ := hf.regularity ε hε
    refine ⟨c₁, hc₁, c₂, hc₂, fun n x hx ↦ ?_⟩
    rw [← derivWithin_congr (fun y hy ↦ hfg n y hy) (hfg n x hx)]
    exact hreg n x hx

/-- A `d`-decaying infinite iterated function system on `[0, 1]` (in the sense of Jordan–Rams),
defined as a `ξ`-regular iIFS with power-law weights `ξₙ = n ^ d`. -/
class IsDecayIFS (f : ℕ+ → ℝ → ℝ) (d : ℝ) : Prop extends
    IsXiRegularIFS f (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ d)

/-- Logical characterization of `Dynamics.IsDecayIFS`. -/
@[grind =]
theorem isDecayIFS_iff {f : ℕ+ → ℝ → ℝ} {d : ℝ} :
    IsDecayIFS f d ↔ IsXiRegularIFS f (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ d) :=
  ⟨fun h ↦ h.toIsXiRegularIFS, fun h ↦ { toIsXiRegularIFS := h }⟩

/-- `[0, 1]`-extensionality transfer for `Dynamics.IsDecayIFS`. -/
theorem IsDecayIFS.congr {f g : ℕ+ → ℝ → ℝ} {d : ℝ} (hf : IsDecayIFS f d)
    (hfg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1, f n x = g n x) :
    IsDecayIFS g d where
  toIsXiRegularIFS := hf.toIsXiRegularIFS.congr hfg

/-- The Bounded Distortion Property (BDP) on `[0, 1]` for a branch family `f : ℕ+ → ℝ → ℝ`. -/
class IsBoundedDistortionIFS (f : ℕ+ → ℝ → ℝ) : Prop where
  /-- Existence of a uniform distortion constant `κ ≥ 1` across all nonempty finite words `w` and
  all `x, y ∈ [0, 1]`. -/
  bdp :
    ∃ κ : ℝ, 1 ≤ κ ∧
      ∀ (w : List ℕ+), w ≠ [] →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          |derivWithin (ifsWord f w) (Set.Icc 0 1) x| ≤
            κ * |derivWithin (ifsWord f w) (Set.Icc 0 1) y|

/-- Logical characterization of `Dynamics.IsBoundedDistortionIFS`. -/
@[grind =]
theorem isBoundedDistortionIFS_iff {f : ℕ+ → ℝ → ℝ} :
    IsBoundedDistortionIFS f ↔
      ∃ κ : ℝ, 1 ≤ κ ∧
        ∀ (w : List ℕ+), w ≠ [] →
          ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
            |derivWithin (ifsWord f w) (Set.Icc 0 1) x| ≤
              κ * |derivWithin (ifsWord f w) (Set.Icc 0 1) y| :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Under `[IsBoundedDistortionIFS f]`, the distortion bound extends to all finite words
`w : List ℕ+`, including the empty word `w = []`. -/
theorem exists_bdp_all_words {f : ℕ+ → ℝ → ℝ} [IsBoundedDistortionIFS f] :
    ∃ κ : ℝ, 1 ≤ κ ∧
      ∀ (w : List ℕ+),
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          |derivWithin (ifsWord f w) (Set.Icc 0 1) x| ≤
            κ * |derivWithin (ifsWord f w) (Set.Icc 0 1) y| := by
  obtain ⟨κ, hκ, hbdp⟩ := IsBoundedDistortionIFS.bdp (f := f)
  refine ⟨κ, hκ, fun w x hx y hy ↦ ?_⟩
  rcases eq_or_ne w [] with rfl | hw
  · rw [ifsWord_nil, derivWithin_id x (Set.Icc 0 1) (uniqueDiffOn_Icc_zero_one x hx),
      derivWithin_id y (Set.Icc 0 1) (uniqueDiffOn_Icc_zero_one y hy), abs_one, mul_one]
    exact hκ
  · exact hbdp w hw x hx y hy

/-- `[0, 1]`-extensionality transfer for `Dynamics.IsBoundedDistortionIFS` when `f` preserves
`[0, 1]`. -/
theorem IsBoundedDistortionIFS.congr {f g : ℕ+ → ℝ → ℝ} (hf : IsBoundedDistortionIFS f)
    (hmaps : ∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1))
    (hfg : ∀ n : ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1, f n x = g n x) :
    IsBoundedDistortionIFS g where
  bdp := by
    obtain ⟨κ, hκ, hbdp⟩ := hf.bdp
    refine ⟨κ, hκ, fun w hw x hx y hy ↦ ?_⟩
    have heq : Set.EqOn (ifsWord f w) (ifsWord g w) (Set.Icc 0 1) :=
      ifsWord_eqOn (fun a _ ↦ hmaps a) (fun a _ z hz ↦ hfg a z hz)
    rw [← derivWithin_congr heq (heq hx), ← derivWithin_congr heq (heq hy)]
    exact hbdp w hw x hx y hy

end InfiniteIFS

/-! ### Section 3: Digit Sets, Minimum Digit, Exponents, and Thresholds -/

section DigitSetsAndExponents

/-- Minimum element `min D` of a subset `D ⊆ ℕ+`, defaulting to `1` if `D` is empty. -/
noncomputable def minDigit (D : Set ℕ+) : ℕ+ := by
  classical
  exact if h : D.Nonempty then PNat.find h else 1

/-- Definitional unfolding of `Dynamics.minDigit`. -/
theorem minDigit_def (D : Set ℕ+) :
    minDigit D =
      @dite ℕ+ D.Nonempty (Classical.propDecidable _)
        (fun h ↦ @PNat.find (· ∈ D) (Classical.decPred _) h) (fun _ ↦ 1) := by
  rfl

/-- For empty `D`, `minDigit ∅ = 1`. -/
@[simp, grind =]
theorem minDigit_empty : minDigit ∅ = 1 := by
  simp [minDigit_def]

/-- For nonempty `D`, `minDigit D` belongs to `D`. -/
theorem minDigit_mem {D : Set ℕ+} (hD : D.Nonempty) : minDigit D ∈ D := by
  classical
  simp only [minDigit_def, hD, ↓reduceDIte]
  exact @PNat.find_spec (· ∈ D) (Classical.decPred _) hD

/-- Every element `d ∈ D` is at least `minDigit D`. -/
theorem minDigit_le {D : Set ℕ+} {d : ℕ+} (hd : d ∈ D) : minDigit D ≤ d := by
  classical
  have hD : D.Nonempty := ⟨d, hd⟩
  simp only [minDigit_def, hD, ↓reduceDIte]
  exact @PNat.find_min' (· ∈ D) (Classical.decPred _) hD d hd

/-- For nonempty `D`, `k ≤ minDigit D` holds if and only if `k ≤ d` for all `d ∈ D`. -/
theorem le_minDigit_iff {D : Set ℕ+} (hD : D.Nonempty) {k : ℕ+} :
    k ≤ minDigit D ↔ ∀ d ∈ D, k ≤ d :=
  ⟨fun hk _ hd ↦ hk.trans (minDigit_le hd), fun h ↦ h (minDigit D) (minDigit_mem hD)⟩

/-- For nonempty `D`, `minDigit D = k` holds if and only if `k ∈ D` is a lower bound of `D`. -/
theorem minDigit_eq_iff {D : Set ℕ+} (hD : D.Nonempty) {k : ℕ+} :
    minDigit D = k ↔ k ∈ D ∧ ∀ d ∈ D, k ≤ d :=
  ⟨fun h ↦ h ▸ ⟨minDigit_mem hD, fun _ hd ↦ minDigit_le hd⟩,
    fun ⟨hk, hle⟩ ↦ le_antisymm (minDigit_le hk) (hle _ (minDigit_mem hD))⟩

/-- On the full positive-integer set `Set.univ`, `minDigit Set.univ = 1`. -/
@[simp, grind =]
theorem minDigit_univ : minDigit Set.univ = 1 :=
  (minDigit_eq_iff Set.univ_nonempty).mpr ⟨trivial, fun _ _ ↦ one_le⟩

/-- On a singleton `{d}`, `minDigit {d} = d`. -/
@[simp, grind =]
theorem minDigit_singleton (d : ℕ+) : minDigit {d} = d :=
  (minDigit_eq_iff (Set.singleton_nonempty d)).mpr ⟨rfl, fun _ h ↦ h.ge⟩

/-- Real-cast lower bound `(1 : ℝ) ≤ (minDigit D : ℝ)`. -/
theorem one_le_cast_minDigit (D : Set ℕ+) : (1 : ℝ) ≤ (minDigit D : ℝ) := by
  exact_mod_cast (one_le : (1 : ℕ+) ≤ minDigit D)

/-- Strict positivity `(0 : ℝ) < (minDigit D : ℝ)`. -/
theorem cast_minDigit_pos (D : Set ℕ+) : (0 : ℝ) < (minDigit D : ℝ) :=
  lt_of_lt_of_le zero_lt_one (one_le_cast_minDigit D)

/-- The divergent digit set `𝔼(f, D)` consisting of points `x ∈ Λ(f)` whose chosen digits all lie
in `D` and tend to `∞`. -/
def divergentDigitSet (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+) : Set ℝ :=
  {x ∈ ifsAttractor f |
    (∀ n : ℕ+, ifsDigit f x n ∈ D) ∧ Filter.Tendsto (ifsDigit f x) Filter.atTop Filter.atTop}

/-- Definitional unfolding of `Dynamics.divergentDigitSet`. -/
theorem divergentDigitSet_def (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+) :
    divergentDigitSet f D =
      {x ∈ ifsAttractor f |
        (∀ n : ℕ+, ifsDigit f x n ∈ D) ∧
          Filter.Tendsto (ifsDigit f x) Filter.atTop Filter.atTop} := by
  rfl

/-- Membership characterization for `Dynamics.divergentDigitSet`. -/
@[simp, grind =]
theorem mem_divergentDigitSet_iff {f : ℕ+ → ℝ → ℝ} {D : Set ℕ+} {x : ℝ} :
    x ∈ divergentDigitSet f D ↔
      x ∈ ifsAttractor f ∧
        (∀ n : ℕ+, ifsDigit f x n ∈ D) ∧
          Filter.Tendsto (ifsDigit f x) Filter.atTop Filter.atTop := by
  rfl

/-- `divergentDigitSet f D` is contained in `ifsAttractor f`. -/
theorem divergentDigitSet_subset_ifsAttractor (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+) :
    divergentDigitSet f D ⊆ ifsAttractor f := by
  exact fun _ hx ↦ hx.1

/-- Monotonicity of `divergentDigitSet f D` with respect to `D`. -/
theorem divergentDigitSet_mono {f : ℕ+ → ℝ → ℝ} {D₁ D₂ : Set ℕ+} (h : D₁ ⊆ D₂) :
    divergentDigitSet f D₁ ⊆ divergentDigitSet f D₂ := by
  exact fun _ ⟨hx, hd, ht⟩ ↦ ⟨hx, fun n ↦ h (hd n), ht⟩

/-- The convergence exponent `s₀(D; ξ) = inf {s ≥ 0 : ∑_{n ∈ D} 1 / ξₙˢ < ∞}` of a digit set
`D ⊆ ℕ+` with respect to weights `ξ : ℕ+ → ℝ`. -/
noncomputable def convergenceExponent (D : Set ℕ+) (ξ : ℕ+ → ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ 1 / (ξ n.1) ^ s}

/-- Definitional unfolding of `Dynamics.convergenceExponent`. -/
theorem convergenceExponent_def (D : Set ℕ+) (ξ : ℕ+ → ℝ) :
    convergenceExponent D ξ = sInf {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ 1 / (ξ n.1) ^ s} := by
  rfl

/-- The set of nonnegative summability exponents defining `convergenceExponent D ξ` is bounded
below by `0`. -/
theorem bddBelow_convergenceExponentSet (D : Set ℕ+) (ξ : ℕ+ → ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ 1 / (ξ n.1) ^ s} :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- The convergence exponent `convergenceExponent D ξ` is nonnegative. -/
theorem convergenceExponent_nonneg (D : Set ℕ+) (ξ : ℕ+ → ℝ) :
    0 ≤ convergenceExponent D ξ := by
  rw [convergenceExponent_def]
  exact Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Any `s ≥ 0` making `n ↦ 1 / (ξ n.1) ^ s` summable on `D` upper-bounds
`convergenceExponent D ξ`. -/
theorem convergenceExponent_le_of_summable {D : Set ℕ+} {ξ : ℕ+ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hsum : Summable fun n : D ↦ 1 / (ξ n.1) ^ s) :
    convergenceExponent D ξ ≤ s := by
  rw [convergenceExponent_def]
  exact csInf_le (bddBelow_convergenceExponentSet D ξ) ⟨hs, hsum⟩

/-- For `0 ≤ s < convergenceExponent D ξ`, the series `∑_{n ∈ D} 1 / (ξ n.1) ^ s` diverges. -/
theorem not_summable_of_lt_convergenceExponent {D : Set ℕ+} {ξ : ℕ+ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hlt : s < convergenceExponent D ξ) :
    ¬ Summable fun n : D ↦ 1 / (ξ n.1) ^ s :=
  fun hsum ↦ (convergenceExponent_le_of_summable hs hsum).not_gt hlt

/-- The set `S(f, D, φ) = {x ∈ 𝔼(f, D) : ∀ n ∈ ℕ+, aₙ(x) ≤ φ(n)}` of points with restricted
digits growing at most as fast as `φ : ℕ+ → ℝ`. -/
def slowlyGrowingDigitSet (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+) (φ : ℕ+ → ℝ) : Set ℝ :=
  {x ∈ divergentDigitSet f D | ∀ n : ℕ+, (ifsDigit f x n : ℝ) ≤ φ n}

/-- Definitional unfolding of `Dynamics.slowlyGrowingDigitSet`. -/
theorem slowlyGrowingDigitSet_def (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+) (φ : ℕ+ → ℝ) :
    slowlyGrowingDigitSet f D φ =
      {x ∈ divergentDigitSet f D | ∀ n : ℕ+, (ifsDigit f x n : ℝ) ≤ φ n} := by
  rfl

/-- Membership characterization for `Dynamics.slowlyGrowingDigitSet`. -/
@[simp, grind =]
theorem mem_slowlyGrowingDigitSet_iff {f : ℕ+ → ℝ → ℝ} {D : Set ℕ+} {φ : ℕ+ → ℝ} {x : ℝ} :
    x ∈ slowlyGrowingDigitSet f D φ ↔
      x ∈ divergentDigitSet f D ∧ ∀ n : ℕ+, (ifsDigit f x n : ℝ) ≤ φ n := by
  rfl

/-- `slowlyGrowingDigitSet f D φ` is contained in `divergentDigitSet f D`. -/
theorem slowlyGrowingDigitSet_subset_divergentDigitSet
    (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+) (φ : ℕ+ → ℝ) :
    slowlyGrowingDigitSet f D φ ⊆ divergentDigitSet f D := by
  exact fun _ hx ↦ hx.1

/-- Pointwise monotonicity `φ₁ ≤ φ₂` implies inclusion of `slowlyGrowingDigitSet`. -/
theorem slowlyGrowingDigitSet_mono {f : ℕ+ → ℝ → ℝ} {D : Set ℕ+} {φ₁ φ₂ : ℕ+ → ℝ}
    (hφ : ∀ n : ℕ+, φ₁ n ≤ φ₂ n) :
    slowlyGrowingDigitSet f D φ₁ ⊆ slowlyGrowingDigitSet f D φ₂ := by
  exact fun _ ⟨hx, hb⟩ ↦ ⟨hx, fun n ↦ (hb n).trans (hφ n)⟩

/-- Lower bound threshold `M(D) = max(min D, (min D) ^ (m * max_i t_i))` for weighted products of
`m : ℕ+` digits with exponent vector `t : Fin m → ℝ`. -/
noncomputable def productThreshold {m : ℕ+} (D : Set ℕ+) (t : Fin m → ℝ) : ℝ :=
  max (minDigit D : ℝ) ((minDigit D : ℝ) ^ ((m : ℝ) * Finset.univ.sup' Finset.univ_nonempty t))

/-- Definitional unfolding of `Dynamics.productThreshold`. -/
theorem productThreshold_def {m : ℕ+} (D : Set ℕ+) (t : Fin m → ℝ) :
    productThreshold D t =
      max (minDigit D : ℝ)
        ((minDigit D : ℝ) ^ ((m : ℝ) * Finset.univ.sup' Finset.univ_nonempty t)) := by
  rfl

/-- `(minDigit D : ℝ)` is bounded above by `productThreshold D t`. -/
theorem minDigit_le_productThreshold {m : ℕ+} (D : Set ℕ+) (t : Fin m → ℝ) :
    (minDigit D : ℝ) ≤ productThreshold D t := by
  rw [productThreshold_def]
  exact le_max_left _ _

/-- For every coordinate `i : Fin m`, `(minDigit D : ℝ) ^ ((m : ℝ) * t i) ≤ productThreshold D t`.
-/
theorem rpow_minDigit_le_productThreshold {m : ℕ+} (D : Set ℕ+) (t : Fin m → ℝ) (i : Fin m) :
    (minDigit D : ℝ) ^ ((m : ℝ) * t i) ≤ productThreshold D t := by
  rw [productThreshold_def]
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_cast_minDigit D) ?_).trans (le_max_right _ _)
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' t (Finset.mem_univ i)) (Nat.cast_nonneg _)

/-- `(1 : ℝ)` is bounded above by `productThreshold D t`. -/
theorem one_le_productThreshold {m : ℕ+} (D : Set ℕ+) (t : Fin m → ℝ) :
    (1 : ℝ) ≤ productThreshold D t :=
  (one_le_cast_minDigit D).trans (minDigit_le_productThreshold D t)

/-- The weighted product set `Pₘ(f, D, φ, t, g)` of points `x ∈ 𝔼(f, D)` satisfying
`∏_{i = 1}^m a_{gᵢ(n)}(x) ^ tᵢ ≤ φ(n)` for all `n ∈ ℕ+`. -/
def weightedProductDigitSet {m : ℕ+} (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+) (φ : ℕ+ → ℝ)
    (t : Fin m → ℝ) (g : Fin m → ℕ+ → ℕ+) : Set ℝ :=
  {x ∈ divergentDigitSet f D |
    ∀ n : ℕ+, (∏ i : Fin m, (ifsDigit f x (g i n) : ℝ) ^ (t i)) ≤ φ n}

/-- Definitional unfolding of `Dynamics.weightedProductDigitSet`. -/
theorem weightedProductDigitSet_def {m : ℕ+} (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+) (φ : ℕ+ → ℝ)
    (t : Fin m → ℝ) (g : Fin m → ℕ+ → ℕ+) :
    weightedProductDigitSet f D φ t g =
      {x ∈ divergentDigitSet f D |
        ∀ n : ℕ+, (∏ i : Fin m, (ifsDigit f x (g i n) : ℝ) ^ (t i)) ≤ φ n} := by
  rfl

/-- Membership characterization for `Dynamics.weightedProductDigitSet`. -/
@[simp, grind =]
theorem mem_weightedProductDigitSet_iff {m : ℕ+} {f : ℕ+ → ℝ → ℝ} {D : Set ℕ+} {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} {g : Fin m → ℕ+ → ℕ+} {x : ℝ} :
    x ∈ weightedProductDigitSet f D φ t g ↔
      x ∈ divergentDigitSet f D ∧
        ∀ n : ℕ+, (∏ i : Fin m, (ifsDigit f x (g i n) : ℝ) ^ (t i)) ≤ φ n := by
  rfl

/-- `weightedProductDigitSet f D φ t g` is contained in `divergentDigitSet f D`. -/
theorem weightedProductDigitSet_subset_divergentDigitSet {m : ℕ+} (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+)
    (φ : ℕ+ → ℝ) (t : Fin m → ℝ) (g : Fin m → ℕ+ → ℕ+) :
    weightedProductDigitSet f D φ t g ⊆ divergentDigitSet f D := by
  exact fun _ hx ↦ hx.1

/-- Pointwise monotonicity `φ₁ ≤ φ₂` implies inclusion of `weightedProductDigitSet`. -/
theorem weightedProductDigitSet_mono {m : ℕ+} {f : ℕ+ → ℝ → ℝ} {D : Set ℕ+} {φ₁ φ₂ : ℕ+ → ℝ}
    {t : Fin m → ℝ} {g : Fin m → ℕ+ → ℕ+} (hφ : ∀ n : ℕ+, φ₁ n ≤ φ₂ n) :
    weightedProductDigitSet f D φ₁ t g ⊆ weightedProductDigitSet f D φ₂ t g := by
  exact fun _ ⟨hx, hb⟩ ↦ ⟨hx, fun n ↦ (hb n).trans (hφ n)⟩

/-- Hirst's continued-fraction set `E(D)` of irrational `x ∈ (0, 1)` whose regular continued
fraction partial quotients all belong to `D ⊆ ℕ+` and diverge to `∞`. -/
def hirstSet (D : Set ℕ+) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 |
    Irrational x ∧
      (∀ n : ℕ+, ∃ d ∈ D, GenContFract.cfDigit x n = (d : ℕ)) ∧
        Filter.Tendsto (fun n : ℕ+ ↦ GenContFract.cfDigit x n) Filter.atTop Filter.atTop}

/-- Definitional unfolding of `Dynamics.hirstSet`. -/
theorem hirstSet_def (D : Set ℕ+) :
    hirstSet D =
      {x ∈ Set.Ioo (0 : ℝ) 1 |
        Irrational x ∧
          (∀ n : ℕ+, ∃ d ∈ D, GenContFract.cfDigit x n = (d : ℕ)) ∧
            Filter.Tendsto (fun n : ℕ+ ↦ GenContFract.cfDigit x n) Filter.atTop Filter.atTop} := by
  rfl

/-- Membership characterization for `Dynamics.hirstSet`. -/
@[simp, grind =]
theorem mem_hirstSet_iff {D : Set ℕ+} {x : ℝ} :
    x ∈ hirstSet D ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
        Irrational x ∧
          (∀ n : ℕ+, ∃ d ∈ D, GenContFract.cfDigit x n = (d : ℕ)) ∧
            Filter.Tendsto (fun n : ℕ+ ↦ GenContFract.cfDigit x n) Filter.atTop Filter.atTop := by
  rfl

/-- `hirstSet D` is contained in `(0, 1)`. -/
theorem hirstSet_subset_Ioo (D : Set ℕ+) : hirstSet D ⊆ Set.Ioo 0 1 := by
  exact fun _ hx ↦ hx.1

/-- Monotonicity of `hirstSet D` with respect to `D`. -/
theorem hirstSet_mono {D₁ D₂ : Set ℕ+} (h : D₁ ⊆ D₂) : hirstSet D₁ ⊆ hirstSet D₂ := by
  exact fun _ ⟨hx, hirr, hd, ht⟩ ↦
    ⟨hx, hirr, fun n ↦ let ⟨d, hdD, heq⟩ := hd n; ⟨d, h hdD, heq⟩, ht⟩

/-- Hirst's exponent of convergence `τ(D) = inf {s ≥ 0 : ∑_{n ∈ D} n⁻ˢ < ∞}` for `D ⊆ ℕ+`. -/
noncomputable def hirstExponent (D : Set ℕ+) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ ((n.1 : ℕ) : ℝ) ^ (-s)}

/-- Definitional unfolding of `Dynamics.hirstExponent`. -/
theorem hirstExponent_def (D : Set ℕ+) :
    hirstExponent D = sInf {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ ((n.1 : ℕ) : ℝ) ^ (-s)} := by
  rfl

/-- The set of nonnegative summability exponents defining `hirstExponent D` is bounded below by
`0`. -/
theorem bddBelow_hirstExponentSet (D : Set ℕ+) :
    BddBelow {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ ((n.1 : ℕ) : ℝ) ^ (-s)} :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- Hirst's exponent `hirstExponent D` is nonnegative. -/
theorem hirstExponent_nonneg (D : Set ℕ+) : 0 ≤ hirstExponent D := by
  rw [hirstExponent_def]
  exact Real.sInf_nonneg fun _ hs ↦ hs.1

private lemma summable_hirst_of_one_lt (D : Set ℕ+) {s : ℝ} (hs : 1 < s) :
    Summable fun n : D ↦ ((n.1 : ℕ) : ℝ) ^ (-s) := by
  have hinj : Function.Injective (fun n : D ↦ (n.1 : ℕ)) :=
    fun a b h ↦ Subtype.ext (PNat.coe_inj.mp h)
  exact (Real.summable_nat_rpow.mpr (by linarith)).comp_injective hinj

/-- Hirst's exponent satisfies `hirstExponent D ≤ 1` for every `D ⊆ ℕ+`. -/
theorem hirstExponent_le_one (D : Set ℕ+) : hirstExponent D ≤ 1 := by
  rw [hirstExponent_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact csInf_le (bddBelow_hirstExponentSet D)
    ⟨by linarith, summable_hirst_of_one_lt D (by linarith)⟩

/-- Exact relation `τ(D) = 2 s₀(D; (n²)_{n ≥ 1})` between `Dynamics.hirstExponent` and
`Dynamics.convergenceExponent` with quadratic weights `ξₙ = n²`. -/
theorem hirstExponent_eq_two_mul_convergenceExponent (D : Set ℕ+) :
    hirstExponent D = 2 * convergenceExponent D (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ)) := by
  let ξ : ℕ+ → ℝ := fun n ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ)
  let S₁ : Set ℝ := {t : ℝ | 0 ≤ t ∧ Summable fun n : D ↦ ((n.1 : ℕ) : ℝ) ^ (-t)}
  let S₂ : Set ℝ := {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ 1 / (ξ n.1) ^ s}
  have hterm : ∀ (s : ℝ) (n : D), 1 / (ξ n.1) ^ s = ((n.1 : ℕ) : ℝ) ^ (-(2 * s)) := fun s n ↦ by
    have hnn : (0 : ℝ) ≤ ((n.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [one_div, ← Real.rpow_mul hnn 2 s, ← Real.rpow_neg hnn (2 * s)]
  have hmem : ∀ s : ℝ, s ∈ S₂ ↔ 2 * s ∈ S₁ := fun s ↦ by
    simp only [S₁, S₂, Set.mem_ofPred_eq, hterm s]
    exact ⟨fun ⟨hs, hsum⟩ ↦ ⟨by linarith, hsum⟩, fun ⟨hs, hsum⟩ ↦ ⟨by linarith, hsum⟩⟩
  have hS₁_ne : S₁.Nonempty := ⟨2, by norm_num, summable_hirst_of_one_lt D one_lt_two⟩
  have hS₂_ne : S₂.Nonempty :=
    ⟨1, (hmem 1).mpr ⟨by norm_num, by simpa using summable_hirst_of_one_lt D one_lt_two⟩⟩
  rw [hirstExponent_def, convergenceExponent_def]
  change sInf S₁ = 2 * sInf S₂
  refine le_antisymm ?_ ?_
  · have hle : sInf S₁ / 2 ≤ sInf S₂ :=
      le_csInf hS₂_ne fun s hs ↦ by
        linarith [csInf_le (bddBelow_hirstExponentSet D) ((hmem s).mp hs)]
    linarith
  · refine le_csInf hS₁_ne fun t ht ↦ ?_
    have ht2 : t / 2 ∈ S₂ := (hmem (t / 2)).mpr (by ring_nf; exact ht)
    linarith [csInf_le (bddBelow_convergenceExponentSet D ξ) ht2]

end DigitSetsAndExponents

/-! ### Section 4: Cantor Interval Families -/

section CantorFamilies

/-- The level-`n` children `Kidₙ(A) = {B ∈ 𝒜 (n + 1) | B ⊆ A}` of a set `A` in a sequence of
finite set families `𝒜 : ℕ → Finset (Set ℝ)`. -/
noncomputable def cantorKids (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (A : Set ℝ) : Finset (Set ℝ) := by
  classical
  exact {B ∈ 𝒜 (n + 1) | B ⊆ A}

/-- Definitional unfolding of `Dynamics.cantorKids`. -/
theorem cantorKids_def (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (A : Set ℝ) :
    cantorKids 𝒜 n A =
      @Finset.filter (Set ℝ) (· ⊆ A) (Classical.decPred _) (𝒜 (n + 1)) := by
  rfl

/-- Membership characterization `B ∈ cantorKids 𝒜 n A ↔ B ∈ 𝒜 (n + 1) ∧ B ⊆ A`. -/
@[simp, grind =]
theorem mem_cantorKids_iff {𝒜 : ℕ → Finset (Set ℝ)} {n : ℕ} {A B : Set ℝ} :
    B ∈ cantorKids 𝒜 n A ↔ B ∈ 𝒜 (n + 1) ∧ B ⊆ A := by
  classical
  simp [cantorKids_def]

/-- Filter representation `cantorKids 𝒜 n A = {B ∈ 𝒜 (n + 1) | B ⊆ A}` for any decidability
instance on `(· ⊆ A)`. -/
theorem cantorKids_eq_filter (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (A : Set ℝ)
    [DecidablePred (· ⊆ A)] :
    cantorKids 𝒜 n A = {B ∈ 𝒜 (n + 1) | B ⊆ A} := by
  ext B
  simp [mem_cantorKids_iff]

/-- Every child in `cantorKids 𝒜 n A` belongs to `𝒜 (n + 1)`. -/
theorem cantorKids_subset (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (A : Set ℝ) :
    cantorKids 𝒜 n A ⊆ 𝒜 (n + 1) :=
  fun _ hB ↦ (mem_cantorKids_iff.mp hB).1

/-- The Cantor limit set `𝐀_∞ = ⋂ n : ℕ, ⋃ A ∈ 𝒜 n, A` of a sequence of finite set families
`𝒜 : ℕ → Finset (Set ℝ)`. -/
def cantorLimitSet (𝒜 : ℕ → Finset (Set ℝ)) : Set ℝ :=
  ⋂ n : ℕ, ⋃ A ∈ 𝒜 n, A

/-- Definitional unfolding of `Dynamics.cantorLimitSet`. -/
theorem cantorLimitSet_def (𝒜 : ℕ → Finset (Set ℝ)) :
    cantorLimitSet 𝒜 = ⋂ n : ℕ, ⋃ A ∈ 𝒜 n, A := by
  rfl

/-- Membership characterization `x ∈ cantorLimitSet 𝒜 ↔ ∀ n : ℕ, ∃ A ∈ 𝒜 n, x ∈ A`. -/
@[simp, grind =]
theorem mem_cantorLimitSet_iff {𝒜 : ℕ → Finset (Set ℝ)} {x : ℝ} :
    x ∈ cantorLimitSet 𝒜 ↔ ∀ n : ℕ, ∃ A ∈ 𝒜 n, x ∈ A := by
  simp [cantorLimitSet_def]

/-- A nested Cantor family `𝒜 : ℕ → Finset (Set ℝ)` of pairwise disjoint non-degenerate compact
subintervals of `[0, 1]` with `#(𝒜 0) = 1`, at least two children per interval at each level,
and maximum interval diameter tending to `0`. -/
class IsCantorIntervalFamily (𝒜 : ℕ → Finset (Set ℝ)) : Prop where
  /-- Every set at level `n` is a compact interval `[a, b] ⊆ [0, 1]` with positive length
  `a < b`. -/
  isCompactInterval :
    ∀ (n : ℕ), ∀ A ∈ 𝒜 n, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ A = Set.Icc a b
  /-- Sets within each level `𝒜 n` are pairwise disjoint. -/
  pairwiseDisjoint : ∀ n : ℕ, (𝒜 n : Set (Set ℝ)).PairwiseDisjoint id
  /-- Level `0` has cardinality `1`. -/
  card_zero : (𝒜 0).card = 1
  /-- Every interval in `𝒜 (n + 1)` is contained in some parent interval in `𝒜 n`. -/
  subset_parent : ∀ (n : ℕ), ∀ B ∈ 𝒜 (n + 1), ∃ A ∈ 𝒜 n, B ⊆ A
  /-- Every interval in `𝒜 n` has at least two children in `𝒜 (n + 1)`. -/
  two_le_card_kids : ∀ (n : ℕ), ∀ A ∈ 𝒜 n, 2 ≤ (cantorKids 𝒜 n A).card
  /-- The maximum diameter `δₙ = sup {diam(A) | A ∈ 𝒜 n}` tends to `0` as `n → ∞`. -/
  diam_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ sSup (Metric.diam '' (𝒜 n : Set (Set ℝ))))
      Filter.atTop (nhds 0)

/-- Logical characterization of `Dynamics.IsCantorIntervalFamily`. -/
@[grind =]
theorem isCantorIntervalFamily_iff {𝒜 : ℕ → Finset (Set ℝ)} :
    IsCantorIntervalFamily 𝒜 ↔
      (∀ (n : ℕ), ∀ A ∈ 𝒜 n, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ A = Set.Icc a b) ∧
        (∀ n : ℕ, (𝒜 n : Set (Set ℝ)).PairwiseDisjoint id) ∧
        (𝒜 0).card = 1 ∧
        (∀ (n : ℕ), ∀ B ∈ 𝒜 (n + 1), ∃ A ∈ 𝒜 n, B ⊆ A) ∧
        (∀ (n : ℕ), ∀ A ∈ 𝒜 n, 2 ≤ (cantorKids 𝒜 n A).card) ∧
        Filter.Tendsto (fun n : ℕ ↦ sSup (Metric.diam '' (𝒜 n : Set (Set ℝ))))
          Filter.atTop (nhds 0) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsCantorIntervalFamily

section WithFamily

variable {𝒜 : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily 𝒜]

/-- Every level `𝒜 n` of a Cantor interval family is nonempty. -/
theorem nonempty_level (n : ℕ) : (𝒜 n).Nonempty := by
  induction n with
  | zero =>
    exact Finset.card_pos.mp (by rw [card_zero (𝒜 := 𝒜)]; exact Nat.zero_lt_one)
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    have hkids : (cantorKids 𝒜 k A).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_kids k A hA))
    exact hkids.mono (cantorKids_subset 𝒜 k A)

/-- For every `A ∈ 𝒜 n`, the child family `cantorKids 𝒜 n A` is nonempty. -/
theorem kids_nonempty {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) : (cantorKids 𝒜 n A).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_kids n A hA))

/-- Every interval `A ∈ 𝒜 n` has strictly positive metric diameter `0 < Metric.diam A`. -/
theorem diam_pos {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) : 0 < Metric.diam A := by
  obtain ⟨a, b, -, hab, -, rfl⟩ := isCompactInterval n A hA
  rw [Real.diam_Icc hab.le]
  exact sub_pos.mpr hab

/-- Every interval `A ∈ 𝒜 n` is compact. -/
theorem isCompact {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) : IsCompact A := by
  obtain ⟨a, b, -, -, -, rfl⟩ := isCompactInterval n A hA
  exact isCompact_Icc

/-- Every interval `A ∈ 𝒜 n` is contained in `[0, 1]`. -/
theorem subset_Icc {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) : A ⊆ Set.Icc 0 1 := by
  obtain ⟨a, b, ha, -, hb, rfl⟩ := isCompactInterval n A hA
  exact Set.Icc_subset_Icc ha hb

/-- Every interval `A ∈ 𝒜 n` is nonempty as a subset of `ℝ`. -/
theorem nonempty_set {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) : A.Nonempty := by
  obtain ⟨a, b, -, hab, -, rfl⟩ := isCompactInterval n A hA
  exact Set.nonempty_Icc.mpr hab.le

end WithFamily

/-- Every set `A ∈ 𝒜 n` has diameter bounded above by the level-`n` diameter supremum
`sSup (Metric.diam '' (𝒜 n : Set (Set ℝ)))`. -/
theorem diam_le_sSup {𝒜 : ℕ → Finset (Set ℝ)} {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) :
    Metric.diam A ≤ sSup (Metric.diam '' (𝒜 n : Set (Set ℝ))) :=
  le_csSup (((𝒜 n).finite_toSet.image Metric.diam).bddAbove) ⟨A, hA, rfl⟩

end IsCantorIntervalFamily

end CantorFamilies

end Dynamics
