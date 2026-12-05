module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_15520.WordCount
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import PaperLib.FieldTheory.IsAlgClosed.Complex

/-!
# Monoid Counting Function Spaces, Bounded Kernels, and Extension Relations

Archimedean normed-field preliminaries, uniformly bounded function spaces via `Memℓp`, min-length
evaluation linear independence, the free monoid counting function space `C(M)`, the bounded-function
kernel `K(M)`, the quotient space `Ĉ(M)`, left and right extension relations `l_w` and `r_w`, and
the canonical basis word set `W` for free monoids.

## Main declarations

- `Papers.arxiv_2306_15520.NormedField.not_bddAbove_natCast_mul_of_not_isUltrametricDist`,
  `Papers.arxiv_2306_15520.NormedField.charZero_of_not_isUltrametricDist`,
  `Papers.arxiv_2306_15520.NormedField.not_isUltrametricDist_rat`,
  `Papers.arxiv_2306_15520.NormedField.not_isUltrametricDist_of_rcLike`.
- `Papers.arxiv_2306_15520.boundedFunctions`,
  `Papers.arxiv_2306_15520.boundedFunctionsLinearEquiv`,
  `Papers.arxiv_2306_15520.linearIndependent_of_min_length_eval`.
- `Papers.arxiv_2306_15520.FreeMonoid.countingSubmodule`,
  `Papers.arxiv_2306_15520.FreeMonoid.elemCountFun`,
  `Papers.arxiv_2306_15520.FreeMonoid.linearIndependent_elemCount_ne_one`,
  `Papers.arxiv_2306_15520.FreeMonoid.countingBasis`,
  `Papers.arxiv_2306_15520.FreeMonoid.boundedKernel`,
  `Papers.arxiv_2306_15520.FreeMonoid.mem_boundedKernel_iff_memℓp`,
  `Papers.arxiv_2306_15520.FreeMonoid.quotCounting`,
  `Papers.arxiv_2306_15520.FreeMonoid.quotElemCount`,
  `Papers.arxiv_2306_15520.FreeMonoid.leftExt`,
  `Papers.arxiv_2306_15520.FreeMonoid.rightExt`,
  `Papers.arxiv_2306_15520.FreeMonoid.leftExt_mem_boundedKernel`,
  `Papers.arxiv_2306_15520.FreeMonoid.rightExt_mem_boundedKernel`,
  `Papers.arxiv_2306_15520.FreeMonoid.basisWords`.

## Source correspondence

- `\label{eq:cdef}` (`main.tex`):
  `FreeMonoid.countingSubmodule`.
- `\label{teor:ker}` (`main.tex`):
  `FreeMonoid.leftExt`, `FreeMonoid.rightExt`.
- `\label{teor:bas}` (`main.tex`):
  `FreeMonoid.basisWords`.
- `\label{lemm:cbas}` (`main.tex`):
  `FreeMonoid.linearIndependent_elemCount_ne_one`, `FreeMonoid.countingBasis`.
- `\label{lem:ext}` (`main.tex`):
  `FreeMonoid.leftExt_mem_boundedKernel`, `FreeMonoid.rightExt_mem_boundedKernel`.
- `\label{def:ind}` (`main.tex`):
  `FreeMonoid.leftExtFun_eq_prefixInd`, `FreeMonoid.rightExtFun_eq_suffixInd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

open scoped ENNReal

namespace NormedField

/-- A non-ultrametric normed field has unbounded natural-number multiples of any nonzero
element. -/
theorem not_bddAbove_natCast_mul_of_not_isUltrametricDist {𝕜 : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    ¬ BddAbove (Set.range fun k : ℕ ↦ ‖(k : 𝕜) * x‖) := by
  have hArch' : _root_.NormedField.IsArchimedean 𝕜 :=
    (_root_.NormedField.isArchimedean_iff_not_isUltrametricDist 𝕜).mpr hArch
  obtain ⟨n, hn⟩ := (_root_.NormedField.isArchimedean_iff 𝕜).mp hArch'
  rintro ⟨C, hC⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖x‖) hn
  have hle : ‖(n : 𝕜)‖ ^ m * ‖x‖ ≤ C := by
    simpa [norm_mul, norm_pow, Nat.cast_pow] using hC ⟨n ^ m, rfl⟩
  linarith [(le_div_iff₀ hxpos).mpr hle]

/-- Every non-ultrametric normed field has characteristic zero. -/
theorem charZero_of_not_isUltrametricDist {𝕜 : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) : CharZero 𝕜 := by
  exact @_root_.NormedField.IsArchimedean.charZero 𝕜 _
    ((_root_.NormedField.isArchimedean_iff_not_isUltrametricDist 𝕜).mpr hArch)

/-- The rational numbers with their standard absolute value are not ultrametric. -/
theorem not_isUltrametricDist_rat : ¬ IsUltrametricDist ℚ := by
  exact (_root_.NormedField.isArchimedean_iff_not_isUltrametricDist ℚ).mp
    _root_.NormedField.instIsArchimedeanRat

/-- Any `RCLike` normed field (such as `ℝ` or `ℂ`) is not ultrametric. -/
theorem not_isUltrametricDist_of_rcLike (𝕜 : Type*) [RCLike 𝕜] : ¬ IsUltrametricDist 𝕜 := by
  exact (_root_.NormedField.isArchimedean_iff_not_isUltrametricDist 𝕜).mp
    ((_root_.NormedField.isArchimedean_iff 𝕜).mpr
      ⟨2, by rw [Nat.cast_ofNat, RCLike.norm_ofNat]; norm_num⟩)

end NormedField

section BoundedFunctions

/-- The `𝕜`-submodule of uniformly bounded functions `X → 𝕜`. -/
def boundedFunctions (𝕜 : Type*) [NormedField 𝕜] (X : Type*) : Submodule 𝕜 (X → 𝕜) where
  carrier := {f : X → 𝕜 | Memℓp f ∞}
  zero_mem' := zero_memℓp (p := ∞)
  add_mem' := Memℓp.add (p := ∞)
  smul_mem' c _ hf := Memℓp.const_smul (p := ∞) hf c

/-- Definitional unfolding of `boundedFunctions`. -/
theorem boundedFunctions_def (𝕜 : Type*) [NormedField 𝕜] (X : Type*) :
    boundedFunctions 𝕜 X =
      { carrier := {f : X → 𝕜 | Memℓp f ∞}
        zero_mem' := zero_memℓp (p := ∞)
        add_mem' := Memℓp.add (p := ∞)
        smul_mem' := fun c _ hf ↦ Memℓp.const_smul (p := ∞) hf c } := by rfl

/-- Membership in `boundedFunctions 𝕜 X` is equivalent to `Memℓp f ∞`. -/
theorem mem_boundedFunctions_iff_memℓp {𝕜 : Type*} [NormedField 𝕜] {X : Type*} {f : X → 𝕜} :
    f ∈ boundedFunctions 𝕜 X ↔ Memℓp f ∞ := by rfl

/-- A function `f : X → 𝕜` lies in `boundedFunctions 𝕜 X` if and only if its norm is uniformly
bounded above. -/
@[simp, grind =] theorem mem_boundedFunctions_iff {𝕜 : Type*} [NormedField 𝕜] {X : Type*}
    {f : X → 𝕜} : f ∈ boundedFunctions 𝕜 X ↔ ∃ C : ℝ, ∀ x : X, ‖f x‖ ≤ C := by
  rw [mem_boundedFunctions_iff_memℓp, memℓp_infty_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ hC ⟨x, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩⟩

/-- Precomposing a bounded function preserves boundedness. -/
theorem mem_boundedFunctions_of_comp {𝕜 : Type*} [NormedField 𝕜] {X Y : Type*} {f : Y → 𝕜}
    (hf : f ∈ boundedFunctions 𝕜 Y) (g : X → Y) : f ∘ g ∈ boundedFunctions 𝕜 X := by
  obtain ⟨C, hC⟩ := mem_boundedFunctions_iff.mp hf
  exact mem_boundedFunctions_iff.mpr ⟨C, fun x ↦ hC (g x)⟩

/-- Precomposing a bounded function on a group by group inversion preserves boundedness. -/
theorem comp_inv_mem_boundedFunctions {𝕜 : Type*} [NormedField 𝕜] {G : Type*} [Group G]
    {f : G → 𝕜} (hf : f ∈ boundedFunctions 𝕜 G) :
    (fun x : G ↦ f x⁻¹) ∈ boundedFunctions 𝕜 G := by
  exact mem_boundedFunctions_of_comp hf Inv.inv

/-- Canonical `𝕜`-linear equivalence between `boundedFunctions 𝕜 X` and `lp (fun _ : X ↦ 𝕜) ∞`. -/
def boundedFunctionsLinearEquiv (𝕜 : Type*) [NormedField 𝕜] (X : Type*) :
    boundedFunctions 𝕜 X ≃ₗ[𝕜] lp (fun _ : X ↦ 𝕜) ∞ where
  toFun f := ⟨f.1, f.2⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] theorem boundedFunctionsLinearEquiv_apply {𝕜 : Type*} [NormedField 𝕜] {X : Type*}
    (f : boundedFunctions 𝕜 X) (x : X) :
    boundedFunctionsLinearEquiv 𝕜 X f x = f.1 x := by rfl

@[simp] theorem boundedFunctionsLinearEquiv_symm_apply {𝕜 : Type*} [NormedField 𝕜] {X : Type*}
    (g : lp (fun _ : X ↦ 𝕜) ∞) :
    ((boundedFunctionsLinearEquiv 𝕜 X).symm g : X → 𝕜) = g := by rfl

end BoundedFunctions

/-- Criterion for linear independence of a family of functions `f : ι → X → 𝕜` via evaluation
points `x : ι → X` ordered by a length function `len : ι → ℕ`. -/
theorem linearIndependent_of_min_length_eval {𝕜 X ι : Type*} [Field 𝕜]
    (f : ι → X → 𝕜) (x : ι → X) (len : ι → ℕ)
    (hself : ∀ i, f i (x i) = 1)
    (hzero : ∀ i j, len j ≤ len i → i ≠ j → f i (x j) = 0) :
    LinearIndependent 𝕜 f := by
  classical
  rw [linearIndependent_iff']
  suffices h : ∀ n : ℕ, ∀ s : Finset ι, s.card = n → ∀ g : ι → 𝕜,
      ∑ i ∈ s, g i • f i = 0 → ∀ i ∈ s, g i = 0 from fun s g hg i hi ↦ h s.card s rfl g hg i hi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs g hg
    by_cases hne : s.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image len hne
      have heval : (∑ i ∈ s, g i • f i) (x i₀) = 0 := by rw [hg]; rfl
      rw [Finset.sum_apply] at heval
      have hterm : ∀ i ∈ s, (g i • f i) (x i₀) = if i = i₀ then g i₀ else 0 := fun i hi ↦ by
        by_cases heq : i = i₀
        · subst heq; simp [hself]
        · simp [heq, hzero i i₀ (hmin i hi) heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim]
        at heval
      have herase : ∑ i ∈ s.erase i₀, g i • f i = 0 := by
        rw [← Finset.sum_erase_add s (fun i ↦ g i • f i) hi₀, heval, zero_smul, add_zero] at hg
        exact hg
      have ih' := ih (s.erase i₀).card (by rw [← hs]; exact Finset.card_erase_lt_of_mem hi₀)
        (s.erase i₀) rfl g herase
      intro i hi
      by_cases heq : i = i₀
      · subst heq; exact heval
      · exact ih' i (Finset.mem_erase.mpr ⟨heq, hi⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; intro i hi; simp at hi

namespace FreeMonoid

section CountingSpace

variable {α : Type*}

/-- The `𝕜`-vector space `C(M)` of counting functions on `FreeMonoid α`. -/
@[expose] noncomputable def countingSubmodule (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    Submodule 𝕜 (_root_.FreeMonoid α → 𝕜) :=
  Submodule.span 𝕜 (Set.range (elemCount 𝕜 (α := α)))

/-- Definitional unfolding of `FreeMonoid.countingSubmodule`. -/
theorem countingSubmodule_def (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    countingSubmodule 𝕜 α = Submodule.span 𝕜 (Set.range (elemCount 𝕜 (α := α))) := by rfl

/-- The elementary counting function `elemCount 𝕜 w` in `countingSubmodule 𝕜 α`. -/
noncomputable def elemCountFun (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeMonoid α) :
    countingSubmodule 𝕜 α :=
  ⟨elemCount 𝕜 w, Submodule.subset_span ⟨w, rfl⟩⟩

/-- Definitional unfolding of `FreeMonoid.elemCountFun`. -/
theorem elemCountFun_def (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeMonoid α) :
    elemCountFun 𝕜 α w = ⟨elemCount 𝕜 w, Submodule.subset_span ⟨w, rfl⟩⟩ := by rfl

@[simp] theorem coe_elemCountFun (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeMonoid α) :
    (elemCountFun 𝕜 α w : _root_.FreeMonoid α → 𝕜) = elemCount 𝕜 w := by rfl

/-- Over a finite alphabet `α`, `elemCountFun 𝕜 α 1` equals the sum of single-letter counts. -/
theorem elemCountFun_one_eq_sum (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    elemCountFun 𝕜 α 1 = ∑ s : α, elemCountFun 𝕜 α (_root_.FreeMonoid.of s) := by
  ext v; simp only [coe_elemCountFun, Submodule.coe_sum, Finset.sum_apply]
  exact elemCount_one_eq_sum v

/-- Elementary counting functions for non-identity words in `FreeMonoid α` are linearly
independent over any field `𝕜`. -/
theorem linearIndependent_elemCount_ne_one {𝕜 α : Type*} [Field 𝕜] :
    LinearIndependent 𝕜 fun w : {w : _root_.FreeMonoid α // w ≠ 1} ↦ elemCount 𝕜 w.1 := by
  refine linearIndependent_of_min_length_eval (X := _root_.FreeMonoid α)
    (ι := {w : _root_.FreeMonoid α // w ≠ 1}) _ Subtype.val (fun w ↦ w.1.toList.length) ?_ ?_
  · intro w; exact elemCount_self w.2
  · intro i j hlen hij
    classical
    have hne : i.1.toList ≠ j.1.toList := fun h ↦ hij (Subtype.ext (_root_.FreeMonoid.ext h))
    rw [elemCount_eq_cast, WordCount.elemWordCount_eq_zero_of_length_le_of_ne hlen hne,
      Nat.cast_zero]

/-- `elemCountFun` restricted to non-identity words is linearly independent in
`countingSubmodule 𝕜 α`. -/
theorem linearIndependent_elemCountFun_ne_one {𝕜 α : Type*} [Field 𝕜] :
    LinearIndependent 𝕜 fun w : {w : _root_.FreeMonoid α // w ≠ 1} ↦ elemCountFun 𝕜 α w.1 := by
  exact LinearIndependent.of_comp (countingSubmodule 𝕜 α).subtype
    linearIndependent_elemCount_ne_one

/-- Over a finite alphabet `α`, non-identity `elemCountFun` vectors span `countingSubmodule 𝕜 α`. -/
theorem span_elemCountFun_ne_one (𝕜 α : Type*) [Field 𝕜] [Finite α] :
    Submodule.span 𝕜 (Set.range fun w : {w : _root_.FreeMonoid α // w ≠ 1} ↦
      elemCountFun 𝕜 α w.1) = ⊤ := by
  have := Fintype.ofFinite α
  rw [Submodule.eq_top_iff']
  intro f
  have hmem : ∀ w : _root_.FreeMonoid α, elemCountFun 𝕜 α w ∈
      Submodule.span 𝕜 (Set.range fun u : {u : _root_.FreeMonoid α // u ≠ 1} ↦
        elemCountFun 𝕜 α u.1) := fun w ↦ by
    by_cases hw : w = 1
    · subst hw; rw [elemCountFun_one_eq_sum]
      refine Submodule.sum_mem _ fun s _ ↦
        Submodule.subset_span ⟨⟨_root_.FreeMonoid.of s, fun h ↦ ?_⟩, rfl⟩
      simpa using congrArg _root_.FreeMonoid.toList h
    · exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
  have hsub : f.1 ∈ Submodule.map (countingSubmodule 𝕜 α).subtype
      (Submodule.span 𝕜 (Set.range fun u : {u : _root_.FreeMonoid α // u ≠ 1} ↦
        elemCountFun 𝕜 α u.1)) :=
    Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ hw ▸ ⟨elemCountFun 𝕜 α w, hmem w, rfl⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun c _ _ ↦ Submodule.smul_mem _ c) f.2
  obtain ⟨g, hg, hgf⟩ := hsub; exact Subtype.ext hgf ▸ hg

/-- Over a finite alphabet `α`, the canonical basis of `countingSubmodule 𝕜 α` indexed by
non-identity words. -/
noncomputable def countingBasis (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    Module.Basis {w : _root_.FreeMonoid α // w ≠ 1} 𝕜 (countingSubmodule 𝕜 α) :=
  Module.Basis.mk linearIndependent_elemCountFun_ne_one (span_elemCountFun_ne_one 𝕜 α).ge

@[simp] theorem countingBasis_apply (𝕜 α : Type*) [Field 𝕜] [Fintype α]
    (w : {w : _root_.FreeMonoid α // w ≠ 1}) : countingBasis 𝕜 α w = elemCountFun 𝕜 α w.1 := by
  exact Module.Basis.mk_apply _ _ w

end CountingSpace

section QuotientAndExtensions

variable {α : Type*}

/-- The kernel submodule `K(M)` of bounded counting functions in `countingSubmodule 𝕜 α`. -/
noncomputable def boundedKernel (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    Submodule 𝕜 (countingSubmodule 𝕜 α) :=
  (boundedFunctions 𝕜 (_root_.FreeMonoid α)).comap (countingSubmodule 𝕜 α).subtype

/-- Definitional unfolding of `FreeMonoid.boundedKernel`. -/
theorem boundedKernel_def (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    boundedKernel 𝕜 α =
      (boundedFunctions 𝕜 (_root_.FreeMonoid α)).comap (countingSubmodule 𝕜 α).subtype := by
  rfl

/-- Membership in `boundedKernel 𝕜 α` is equivalent to `Memℓp f.1 ∞`. -/
theorem mem_boundedKernel_iff_memℓp {𝕜 : Type*} [NormedField 𝕜] {α : Type*}
    {f : countingSubmodule 𝕜 α} : f ∈ boundedKernel 𝕜 α ↔ Memℓp f.1 ∞ := by
  exact mem_boundedFunctions_iff_memℓp

@[simp, grind =] theorem mem_boundedKernel_iff {𝕜 : Type*} [NormedField 𝕜] {α : Type*}
    {f : countingSubmodule 𝕜 α} :
    f ∈ boundedKernel 𝕜 α ↔ ∃ C : ℝ, ∀ v : _root_.FreeMonoid α, ‖f.1 v‖ ≤ C := by
  exact mem_boundedFunctions_iff

/-- The quotient space `Ĉ(M) = C(M) ⧸ K(M)` of counting functions modulo bounded functions. -/
abbrev quotCounting (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :=
  (countingSubmodule 𝕜 α) ⧸ (boundedKernel 𝕜 α)

/-- Equivalence class `p̂_w` of an elementary counting function in `quotCounting 𝕜 α`. -/
noncomputable def quotElemCount (𝕜 : Type*) [NormedField 𝕜] (α : Type*)
    (w : _root_.FreeMonoid α) : quotCounting 𝕜 α :=
  (boundedKernel 𝕜 α).mkQ (elemCountFun 𝕜 α w)

/-- Definitional unfolding of `FreeMonoid.quotElemCount`. -/
theorem quotElemCount_def (𝕜 : Type*) [NormedField 𝕜] (α : Type*) (w : _root_.FreeMonoid α) :
    quotElemCount 𝕜 α w = (boundedKernel 𝕜 α).mkQ (elemCountFun 𝕜 α w) := by rfl

/-- `quotElemCount 𝕜 α w = 0` if and only if `elemCountFun 𝕜 α w` lies in `boundedKernel 𝕜 α`. -/
theorem quotElemCount_eq_zero_iff (𝕜 : Type*) [NormedField 𝕜] (α : Type*)
    (w : _root_.FreeMonoid α) :
    quotElemCount 𝕜 α w = 0 ↔ elemCountFun 𝕜 α w ∈ boundedKernel 𝕜 α := by
  exact Submodule.Quotient.mk_eq_zero (boundedKernel 𝕜 α)

/-- The left extension relation `l_w = p_w - ∑_{s : α} p_{sw}` as a function. -/
noncomputable def leftExtFun [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeMonoid α) :
    _root_.FreeMonoid α → 𝕜 :=
  elemCount 𝕜 w - ∑ s : α, elemCount 𝕜 (_root_.FreeMonoid.of s * w)

/-- Definitional unfolding of `FreeMonoid.leftExtFun`. -/
theorem leftExtFun_def [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeMonoid α) :
    leftExtFun 𝕜 w = elemCount 𝕜 w - ∑ s : α, elemCount 𝕜 (_root_.FreeMonoid.of s * w) := by rfl

/-- The right extension relation `r_w = p_w - ∑_{s : α} p_{ws}` as a function. -/
noncomputable def rightExtFun [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeMonoid α) :
    _root_.FreeMonoid α → 𝕜 :=
  elemCount 𝕜 w - ∑ s : α, elemCount 𝕜 (w * _root_.FreeMonoid.of s)

/-- Definitional unfolding of `FreeMonoid.rightExtFun`. -/
theorem rightExtFun_def [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeMonoid α) :
    rightExtFun 𝕜 w = elemCount 𝕜 w - ∑ s : α, elemCount 𝕜 (w * _root_.FreeMonoid.of s) := by rfl

/-- The left extension relation `l_w` in `countingSubmodule 𝕜 α`. -/
noncomputable def leftExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeMonoid α) :
    countingSubmodule 𝕜 α :=
  elemCountFun 𝕜 α w - ∑ s : α, elemCountFun 𝕜 α (_root_.FreeMonoid.of s * w)

/-- Definitional unfolding of `FreeMonoid.leftExt`. -/
theorem leftExt_def [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeMonoid α) :
    leftExt 𝕜 w = elemCountFun 𝕜 α w - ∑ s : α, elemCountFun 𝕜 α (_root_.FreeMonoid.of s * w) :=
  by rfl

@[simp] theorem coe_leftExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeMonoid α) :
    (leftExt 𝕜 w : _root_.FreeMonoid α → 𝕜) = leftExtFun 𝕜 w := by
  simp [leftExt_def, leftExtFun_def]

/-- The right extension relation `r_w` in `countingSubmodule 𝕜 α`. -/
noncomputable def rightExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeMonoid α) :
    countingSubmodule 𝕜 α :=
  elemCountFun 𝕜 α w - ∑ s : α, elemCountFun 𝕜 α (w * _root_.FreeMonoid.of s)

/-- Definitional unfolding of `FreeMonoid.rightExt`. -/
theorem rightExt_def [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeMonoid α) :
    rightExt 𝕜 w = elemCountFun 𝕜 α w - ∑ s : α, elemCountFun 𝕜 α (w * _root_.FreeMonoid.of s) :=
  by rfl

@[simp] theorem coe_rightExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeMonoid α) :
    (rightExt 𝕜 w : _root_.FreeMonoid α → 𝕜) = rightExtFun 𝕜 w := by
  simp [rightExt_def, rightExtFun_def]

@[simp] theorem leftExt_one [Fintype α] (𝕜 : Type*) [Field 𝕜] :
    leftExt 𝕜 (1 : _root_.FreeMonoid α) = 0 := by rw [leftExt_def, elemCountFun_one_eq_sum]; simp

@[simp] theorem rightExt_one [Fintype α] (𝕜 : Type*) [Field 𝕜] :
    rightExt 𝕜 (1 : _root_.FreeMonoid α) = 0 := by rw [rightExt_def, elemCountFun_one_eq_sum]; simp

/-- For `w ≠ 1`, `leftExtFun 𝕜 w v` equals the prefix indicator `[w <+: v]`. -/
theorem leftExtFun_eq_prefixInd [Fintype α] [DecidableEq α] (𝕜 : Type*) [Ring 𝕜]
    {w : _root_.FreeMonoid α} (hw : w ≠ 1) (v : _root_.FreeMonoid α) :
    leftExtFun 𝕜 w v = if w.toList <+: v.toList then 1 else 0 := by
  rw [leftExtFun_def]; simpa using elemCount_left_ext_identity (R := 𝕜) hw v

/-- For `w ≠ 1`, `rightExtFun 𝕜 w v` equals the suffix indicator `[w <:+ v]`. -/
theorem rightExtFun_eq_suffixInd [Fintype α] [DecidableEq α] (𝕜 : Type*) [Ring 𝕜]
    {w : _root_.FreeMonoid α} (hw : w ≠ 1) (v : _root_.FreeMonoid α) :
    rightExtFun 𝕜 w v = if w.toList <:+ v.toList then 1 else 0 := by
  rw [rightExtFun_def]; simpa using elemCount_right_ext_identity (R := 𝕜) hw v

/-- Every left extension relation `leftExt 𝕜 w` lies in `boundedKernel 𝕜 α`. -/
theorem leftExt_mem_boundedKernel [Fintype α] (𝕜 : Type*) [NormedField 𝕜]
    (w : _root_.FreeMonoid α) :
    leftExt 𝕜 w ∈ boundedKernel 𝕜 α := by
  classical
  by_cases hw : w = 1
  · subst hw; rw [leftExt_one]; exact Submodule.zero_mem _
  · refine mem_boundedKernel_iff.mpr ⟨1, fun v ↦ ?_⟩
    change ‖(leftExt 𝕜 w : _root_.FreeMonoid α → 𝕜) v‖ ≤ 1
    rw [coe_leftExt, leftExtFun_eq_prefixInd 𝕜 hw v]; split_ifs <;> simp

/-- Every right extension relation `rightExt 𝕜 w` lies in `boundedKernel 𝕜 α`. -/
theorem rightExt_mem_boundedKernel [Fintype α] (𝕜 : Type*) [NormedField 𝕜]
    (w : _root_.FreeMonoid α) :
    rightExt 𝕜 w ∈ boundedKernel 𝕜 α := by
  classical
  by_cases hw : w = 1
  · subst hw; rw [rightExt_one]; exact Submodule.zero_mem _
  · refine mem_boundedKernel_iff.mpr ⟨1, fun v ↦ ?_⟩
    change ‖(rightExt 𝕜 w : _root_.FreeMonoid α → 𝕜) v‖ ≤ 1
    rw [coe_rightExt, rightExtFun_eq_suffixInd 𝕜 hw v]; split_ifs <;> simp

/-- The monoid basis word set `W` relative to `a₁`: words (including `1`) that neither start nor
end with `a₁`. -/
def basisWords (a₁ : α) : Set (_root_.FreeMonoid α) :=
  {w | w.toList.head? ≠ some a₁ ∧ w.toList.getLast? ≠ some a₁}

/-- Definitional unfolding of `FreeMonoid.basisWords`. -/
theorem basisWords_def (a₁ : α) :
    basisWords a₁ = {w : _root_.FreeMonoid α | w.toList.head? ≠ some a₁ ∧
      w.toList.getLast? ≠ some a₁} := by rfl

@[simp, grind =] theorem mem_basisWords_iff (a₁ : α) (w : _root_.FreeMonoid α) :
    w ∈ basisWords a₁ ↔ w.toList.head? ≠ some a₁ ∧ w.toList.getLast? ≠ some a₁ := by rfl

/-- The identity word `1` belongs to `basisWords a₁`. -/
theorem one_mem_basisWords (a₁ : α) : (1 : _root_.FreeMonoid α) ∈ basisWords a₁ := by simp

end QuotientAndExtensions

end FreeMonoid

end Papers.arxiv_2306_15520
