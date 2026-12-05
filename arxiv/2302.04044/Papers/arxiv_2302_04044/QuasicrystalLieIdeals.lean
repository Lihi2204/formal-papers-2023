module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Corradetti, David Chester,
   Raymond Aschheim, and Klee Irwin, "Three Fibonacci-Chain Aperiodic Algebras", arXiv:2302.04044
   (DOI: 10.2989/16073606.2023.2178984), https://arxiv.org/abs/2302.04044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04044.QuasicrystalLie
import Papers.arxiv_2302_04044.FibonacciChain

/-!
# The Fibonacci-Chain Quasicrystal Lie Algebra (Part 2: Ideals and Non-Semisimplicity)

Formalization of the second half of Section 3 of Daniele Corradetti, David Chester, Raymond
Aschheim, and Klee Irwin, *Three Fibonacci-Chain Aperiodic Algebras* (`arXiv:2302.04044`,
`Final-3.2-Aperiodic-Algebras.tex`, lines 438–446): abelian
subwindows, subwindow Lie ideals, non-triviality witnesses, and non-semisimplicity of
`QuasicrystalLie`. All proofs rely exclusively on standard Lean axioms.
-/

namespace Papers.arxiv_2302_04044

public section

open PaperLib.GoldenRatioExpansion

/-! ## Abelian Subwindows, Subwindow Ideals, and Non-Semisimplicity -/

section IdealsAndNonSemisimplicity

open QuasicrystalLie

private lemma lieIdeal_isLieAbelian_of_span_bracket_eq_zero {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] (I : LieIdeal R L) (S : Set L)
    (hI : (I : Submodule R L) = Submodule.span R S)
    (hzero : ∀ a ∈ S, ∀ b ∈ S, (⁅a, b⁆ : L) = 0) :
    IsLieAbelian I := by
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
  change (⁅u, v⁆ : L) = 0
  suffices h : ∀ a ∈ Submodule.span R S, ∀ b ∈ Submodule.span R S, (⁅a, b⁆ : L) = 0 from
    h u (hI ▸ hu) v (hI ▸ hv)
  intro a ha b hb
  have hgen_left : ∀ s ∈ S, (⁅s, b⁆ : L) = 0 := by
    intro s hs
    induction hb using Submodule.span_induction with
    | mem t ht => exact hzero s hs t ht
    | zero => exact lie_zero s
    | add x y _ _ hx hy => rw [lie_add, hx, hy, add_zero]
    | smul r x _ hx => rw [lie_smul, hx, smul_zero]
  induction ha using Submodule.span_induction with
  | mem s hs => exact hgen_left s hs
  | zero => exact zero_lie b
  | add x y _ _ hx hy => rw [add_lie, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_lie, hx, smul_zero]

variable {R : Type*} [CommRing R] [Algebra DirichletInt R]

private lemma bracket_gen_left_eq_zero {Ω : Set ℝ}
    (hgen : ∀ x y : fibModelSet Ω,
      (⁅(gen x : QuasicrystalLie R Ω), gen y⁆ : QuasicrystalLie R Ω) = 0)
    (x : fibModelSet Ω) (v : QuasicrystalLie R Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), v⁆ : QuasicrystalLie R Ω) = 0 := by
  induction v using QuasicrystalLie.ind_quasicrystal with
  | h0 => simp [QuasicrystalLie.bracket_def]
  | hsingle y b v ih_v =>
    rw [QuasicrystalLie.bracket_add, QuasicrystalLie.bracket_smul, hgen, ih_v, smul_zero, add_zero]

private lemma isLieAbelian_of_gen_bracket_eq_zero {Ω : Set ℝ}
    (hgen : ∀ x y : fibModelSet Ω,
      (⁅(gen x : QuasicrystalLie R Ω), gen y⁆ : QuasicrystalLie R Ω) = 0) :
    IsLieAbelian (QuasicrystalLie R Ω) := by
  refine ⟨fun u v ↦ ?_⟩
  induction u using QuasicrystalLie.ind_quasicrystal with
  | h0 => simp [QuasicrystalLie.bracket_def]
  | hsingle x a u ih_u =>
    rw [QuasicrystalLie.add_bracket, QuasicrystalLie.smul_bracket,
      bracket_gen_left_eq_zero hgen, ih_u, smul_zero, add_zero]

/-- For any `a ≥ 1 / 2`, `QuasicrystalLie R (Set.Icc a 1)` is abelian. -/
theorem isLieAbelian_quasicrystalLie_Icc_one_of_half_le {a : ℝ} (ha : 1 / 2 ≤ a) :
    IsLieAbelian (QuasicrystalLie R (Set.Icc a 1)) := by
  refine isLieAbelian_of_gen_bracket_eq_zero fun x y ↦ bracket_gen_of_notMem x y ?_
  have hx := mem_fibModelSet_iff.mp x.2
  have hy := mem_fibModelSet_iff.mp y.2
  have hx_lt : 1 / 2 < dirichletToReal (dirichletStar x.1) :=
    lt_of_le_of_ne (ha.trans hx.1) (dirichletToReal_dirichletStar_ne_half x.1).symm
  have hy_lt : 1 / 2 < dirichletToReal (dirichletStar y.1) :=
    lt_of_le_of_ne (ha.trans hy.1) (dirichletToReal_dirichletStar_ne_half y.1).symm
  rw [Set.mem_Icc, not_and_or]; right; push Not; rw [map_add, map_add]; linarith

private lemma lie_mem_span_subwindow {Ω : Set ℝ} [IsLieAcceptanceWindow Ω]
    (W : Set ℝ) (hW : ∀ x ∈ Ω, ∀ y ∈ W, x + y ∈ Ω → x + y ∈ W)
    {u v : QuasicrystalLie R Ω}
    (hv : v ∈ Submodule.span R {w : QuasicrystalLie R Ω |
      ∃ x : fibModelSet Ω, x.1 ∈ fibModelSet W ∧ w = gen x}) :
    ⁅u, v⁆ ∈ Submodule.span R {w : QuasicrystalLie R Ω |
      ∃ x : fibModelSet Ω, x.1 ∈ fibModelSet W ∧ w = gen x} := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    induction u using QuasicrystalLie.ind_quasicrystal with
    | h0 => rw [zero_lie]; exact Submodule.zero_mem _
    | hsingle x r u ih =>
      rw [add_lie, smul_lie]
      refine Submodule.add_mem _ (Submodule.smul_mem _ r ?_) ih
      by_cases hsum : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Ω
      · rw [bracket_gen_of_mem x y hsum]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x.1 + y.1, hsum⟩, ?_, rfl⟩)
        rw [mem_fibModelSet_iff, map_add, map_add]
        exact hW _ (mem_fibModelSet_iff.mp x.2) _ (mem_fibModelSet_iff.mp hy)
          (by simpa [map_add] using hsum)
      · rw [bracket_gen_of_notMem x y hsum]; exact Submodule.zero_mem _
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [lie_add]; exact Submodule.add_mem _ ih1 ih2
  | smul r _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ r ih

private noncomputable def subwindowIdealOf {Ω : Set ℝ} [IsLieAcceptanceWindow Ω]
    (W : Set ℝ) (hW : ∀ x ∈ Ω, ∀ y ∈ W, x + y ∈ Ω → x + y ∈ W) :
    LieIdeal R (QuasicrystalLie R Ω) where
  toSubmodule := Submodule.span R
    {u : QuasicrystalLie R Ω |
      ∃ x : fibModelSet Ω, x.1 ∈ fibModelSet W ∧ u = gen x}
  lie_mem := lie_mem_span_subwindow W hW

private lemma subwindowIdealOf_isLieAbelian {Ω : Set ℝ} [IsLieAcceptanceWindow Ω]
    (W : Set ℝ) (hW : ∀ x ∈ Ω, ∀ y ∈ W, x + y ∈ Ω → x + y ∈ W)
    (hdisj : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → u + v ∉ Ω) :
    IsLieAbelian (subwindowIdealOf (R := R) W hW) := by
  refine lieIdeal_isLieAbelian_of_span_bracket_eq_zero _ _ rfl ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  by_cases hxy : x = y
  · subst hxy; exact QuasicrystalLie.bracket_self _
  · refine bracket_gen_of_notMem x y ?_
    have hneq : dirichletToReal (dirichletStar x.1) ≠ dirichletToReal (dirichletStar y.1) :=
      fun h ↦ hxy (Subtype.ext (dirichletToReal_star_injective h))
    simpa [map_add] using hdisj _ (mem_fibModelSet_iff.mp hx) _ (mem_fibModelSet_iff.mp hy) hneq

end IdealsAndNonSemisimplicity

section SubwindowIdealSection

open QuasicrystalLie

namespace QuasicrystalLie

variable (R : Type*) [CommRing R] [Algebra DirichletInt R]

/-- For any `c : ℝ`, the $R$-submodule of `QuasicrystalLie R (Set.Icc 0 1)` spanned by
generators `{gen x | x.1 ∈ fibModelSet (Set.Icc c 1)}` is a Lie ideal. -/
@[expose] noncomputable def subwindowIdeal (c : ℝ) :
    LieIdeal R (QuasicrystalLie R (Set.Icc (0 : ℝ) 1)) where
  toSubmodule := Submodule.span R
    {u : QuasicrystalLie R (Set.Icc (0 : ℝ) 1) |
      ∃ x : fibModelSet (Set.Icc (0 : ℝ) 1), x.1 ∈ fibModelSet (Set.Icc c 1) ∧ u = gen x}
  lie_mem {_ _} hv := by
    exact lie_mem_span_subwindow (Set.Icc c 1)
      (fun _ hx _ hy hsum ↦ ⟨by linarith [hx.1, hy.1], (Set.mem_Icc.mp hsum).2⟩) hv

/-- Underlying `Submodule R` of `subwindowIdeal R c`. -/
theorem subwindowIdeal_toSubmodule (c : ℝ) :
    (subwindowIdeal R c : Submodule R (QuasicrystalLie R (Set.Icc (0 : ℝ) 1))) =
      Submodule.span R {u : QuasicrystalLie R (Set.Icc (0 : ℝ) 1) |
        ∃ x : fibModelSet (Set.Icc (0 : ℝ) 1), x.1 ∈ fibModelSet (Set.Icc c 1) ∧ u = gen x} :=
  rfl

/-- Membership characterization for `subwindowIdeal R c`. -/
@[simp, grind =]
theorem mem_subwindowIdeal_iff (c : ℝ) (u : QuasicrystalLie R (Set.Icc (0 : ℝ) 1)) :
    u ∈ subwindowIdeal R c ↔
      u ∈ Submodule.span R {w : QuasicrystalLie R (Set.Icc (0 : ℝ) 1) |
        ∃ x : fibModelSet (Set.Icc (0 : ℝ) 1), x.1 ∈ fibModelSet (Set.Icc c 1) ∧ w = gen x} :=
  Iff.rfl

/-- Every generator `gen x` with `x.1 ∈ fibModelSet (Set.Icc c 1)` belongs to
`subwindowIdeal R c`. -/
theorem gen_mem_subwindowIdeal (c : ℝ) {x : fibModelSet (Set.Icc (0 : ℝ) 1)}
    (hx : x.1 ∈ fibModelSet (Set.Icc c 1)) :
    (gen x : QuasicrystalLie R (Set.Icc (0 : ℝ) 1)) ∈ subwindowIdeal R c :=
  Submodule.subset_span ⟨x, hx, rfl⟩

end QuasicrystalLie

end SubwindowIdealSection

section IdealsPart2

open QuasicrystalLie

variable {R : Type*} [CommRing R] [Algebra DirichletInt R]

namespace QuasicrystalLie

/-- When `c ≤ 1` and `R` is nontrivial, `subwindowIdeal R c` is nonzero. -/
theorem subwindowIdeal_ne_bot [Nontrivial R] {c : ℝ} (hc1 : c ≤ 1) :
    subwindowIdeal R c ≠ ⊥ := by
  have h1 : (1 : DirichletInt) ∈ fibModelSet (Set.Icc c 1) := by
    rw [mem_fibModelSet_iff, map_one, map_one]; exact ⟨hc1, le_rfl⟩
  intro hbot
  have hmem := gen_mem_subwindowIdeal R c (x := ⟨1, one_mem_fibModelSet_Icc_zero_one⟩) h1
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact QuasicrystalLie.gen_ne_zero _ hmem

/-- When `0 < c` and `R` is nontrivial, `subwindowIdeal R c` is a proper ideal. -/
theorem subwindowIdeal_ne_top [Nontrivial R] {c : ℝ} (hc : 0 < c) :
    subwindowIdeal R c ≠ ⊤ := by
  let x₀ : fibModelSet (Set.Icc (0 : ℝ) 1) := ⟨0, zero_mem_fibModelSet_Icc_zero_one⟩
  have hcoeff : ∀ v ∈ subwindowIdeal R c, v.toFinsupp x₀ = 0 := by
    intro v hv
    change v ∈ (subwindowIdeal R c : Submodule R _) at hv
    rw [subwindowIdeal_toSubmodule] at hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨y, hy, rfl⟩ := h
      have hne : y ≠ x₀ := by
        intro heq; have hy0 := mem_fibModelSet_iff.mp hy; rw [heq] at hy0
        simp only [x₀, map_zero] at hy0; linarith [hy0.1]
      rw [toFinsupp_gen, Finsupp.single_eq_of_ne (Ne.symm hne)]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
    | smul r _ _ ih => simp [ih]
  intro htop
  have h0 := hcoeff (gen x₀) (htop ▸ LieSubmodule.mem_top _)
  simp [x₀] at h0

/-- When `1 / 2 ≤ c`, `subwindowIdeal R c` is an abelian Lie ideal. -/
theorem isLieAbelian_subwindowIdeal {c : ℝ} (hc : 1 / 2 ≤ c) :
    IsLieAbelian (subwindowIdeal R c) := by
  refine lieIdeal_isLieAbelian_of_span_bracket_eq_zero _ _ (subwindowIdeal_toSubmodule R c) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  by_cases hxy : x = y
  · subst hxy; exact QuasicrystalLie.bracket_self _
  · refine bracket_gen_of_notMem x y ?_
    have hx1 : 1 / 2 < dirichletToReal (dirichletStar x.1) :=
      lt_of_le_of_ne (hc.trans (mem_fibModelSet_iff.mp hx).1)
        (dirichletToReal_dirichletStar_ne_half x.1).symm
    have hy1 : 1 / 2 < dirichletToReal (dirichletStar y.1) :=
      lt_of_le_of_ne (hc.trans (mem_fibModelSet_iff.mp hy).1)
        (dirichletToReal_dirichletStar_ne_half y.1).symm
    rw [Set.mem_Icc, not_and_or]; right; push Not; rw [map_add, map_add]; linarith

end QuasicrystalLie

private lemma not_hasTrivialRadical_of_subwindow [Nontrivial R] {Ω : Set ℝ}
    [IsLieAcceptanceWindow Ω] (W : Set ℝ) (hW : ∀ x ∈ Ω, ∀ y ∈ W, x + y ∈ Ω → x + y ∈ W)
    (hdisj : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → u + v ∉ Ω)
    (hsub : W ⊆ Ω) {z : DirichletInt} (hz : dirichletToReal (dirichletStar z) ∈ W) :
    ¬ LieAlgebra.HasTrivialRadical R (QuasicrystalLie R Ω) := by
  intro hrad
  let I := subwindowIdealOf (R := R) W hW
  have hI_ab : IsLieAbelian I := subwindowIdealOf_isLieAbelian W hW hdisj
  have hI_bot : I = ⊥ :=
    (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals R _).mp hrad I hI_ab
  have hmem : (gen ⟨z, mem_fibModelSet_iff.mpr (hsub hz)⟩ :
      QuasicrystalLie R Ω) ∈ I :=
    Submodule.subset_span ⟨⟨z, mem_fibModelSet_iff.mpr (hsub hz)⟩, mem_fibModelSet_iff.mpr hz, rfl⟩
  rw [hI_bot, LieSubmodule.mem_bot] at hmem
  exact QuasicrystalLie.gen_ne_zero _ hmem

/-- For any nontrivial commutative `DirichletInt`-algebra `R` and any nonempty closed interval
`Set.Icc a b` with `0 ≤ a * b`, `QuasicrystalLie R (Set.Icc a b)` does not have trivial radical.
-/
theorem not_hasTrivialRadical_quasicrystalLie_Icc [Nontrivial R] {a b : ℝ} (hab : 0 ≤ a * b)
    (hne : (fibModelSet (Set.Icc a b)).Nonempty) :
    ¬ @LieAlgebra.HasTrivialRadical R (QuasicrystalLie R (Set.Icc a b)) _
        (quasicrystalLieRingOfIcc hab) (quasicrystalLieAlgebraOfIcc hab) := by
  let _instWin : IsLieAcceptanceWindow (Set.Icc a b) :=
    isLieAcceptanceWindow_Icc_of_nonneg_mul hab
  obtain ⟨x₀, hx₀⟩ := hne
  have hab_le : a ≤ b := (mem_fibModelSet_iff.mp hx₀).1.trans (mem_fibModelSet_iff.mp hx₀).2
  rcases eq_or_lt_of_le hab_le with rfl | hab_lt
  · intro hrad
    have hAb : IsLieAbelian (QuasicrystalLie R (Set.Icc a a)) := by
      refine isLieAbelian_of_gen_bracket_eq_zero fun x y ↦ ?_
      have hxy : x = y := Subtype.ext (dirichletToReal_star_injective (by
        have hx := mem_fibModelSet_iff.mp x.2; have hy := mem_fibModelSet_iff.mp y.2
        linarith [hx.1, hx.2, hy.1, hy.2]))
      subst hxy; exact QuasicrystalLie.bracket_self _
    have hNontriv := QuasicrystalLie.nontrivial_of_nonempty (R := R) ⟨x₀, hx₀⟩
    have hSub : Subsingleton (QuasicrystalLie R (Set.Icc a a)) :=
      @LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian R (QuasicrystalLie R (Set.Icc a a))
        _ (quasicrystalLieRingOfIcc hab) (quasicrystalLieAlgebraOfIcc hab) hrad hAb
    exact false_of_nontrivial_of_subsingleton (QuasicrystalLie R (Set.Icc a a))
  · rcases mul_nonneg_iff.mp hab with ⟨ha, _⟩ | ⟨_, hb⟩
    · have hc_lt : max a (b / 2) < b :=
        max_lt hab_lt (by linarith [lt_of_le_of_lt ha hab_lt])
      obtain ⟨z, hz⟩ := exists_mem_dirichletStar_Icc hc_lt
      exact not_hasTrivialRadical_of_subwindow (Set.Icc (max a (b / 2)) b)
        (fun x hx y hy hsum ↦ ⟨by linarith [ha.trans hx.1, hy.1], hsum.2⟩)
        (fun u hu v hv huv hmem ↦ by
          rcases lt_or_gt_of_ne huv with hlt | hgt <;>
            linarith [(le_max_right a (b / 2)).trans hu.1, (le_max_right a (b / 2)).trans hv.1,
              hmem.2])
        (fun _ hx ↦ ⟨(le_max_left a (b / 2)).trans hx.1, hx.2⟩) hz
    · have hd_gt : a < min b (a / 2) :=
        lt_min hab_lt (by linarith [lt_of_lt_of_le hab_lt hb])
      obtain ⟨z, hz⟩ := exists_mem_dirichletStar_Icc hd_gt
      exact not_hasTrivialRadical_of_subwindow (Set.Icc a (min b (a / 2)))
        (fun x hx y hy hsum ↦ ⟨hsum.1, by linarith [hx.2.trans hb, hy.2]⟩)
        (fun u hu v hv huv hmem ↦ by
          rcases lt_or_gt_of_ne huv with hlt | hgt <;>
            linarith [hu.2.trans (min_le_right b (a / 2)), hv.2.trans (min_le_right b (a / 2)),
              hmem.1])
        (fun _ hx ↦ ⟨hx.1, hx.2.trans (min_le_left b (a / 2))⟩) hz

/-- For any nontrivial commutative `DirichletInt`-algebra `R` and any nonempty closed interval
`Set.Icc a b` with `0 ≤ a * b`, `QuasicrystalLie R (Set.Icc a b)` is not semisimple. -/
theorem not_isSemisimple_quasicrystalLie_Icc [Nontrivial R] {a b : ℝ} (hab : 0 ≤ a * b)
    (hne : (fibModelSet (Set.Icc a b)).Nonempty) :
    ¬ @LieAlgebra.IsSemisimple R (QuasicrystalLie R (Set.Icc a b)) _
        (quasicrystalLieRingOfIcc hab) (quasicrystalLieAlgebraOfIcc hab) := by
  let _instWin : IsLieAcceptanceWindow (Set.Icc a b) :=
    isLieAcceptanceWindow_Icc_of_nonneg_mul hab
  intro hss
  have hrad : LieAlgebra.HasTrivialRadical R (QuasicrystalLie R (Set.Icc a b)) := inferInstance
  exact not_hasTrivialRadical_quasicrystalLie_Icc hab hne hrad

/-- For any nontrivial commutative `DirichletInt`-algebra `R` and any half-open interval
`Set.Ioc a b` with `0 ≤ a * b` and `a < b`, `QuasicrystalLie R (Set.Ioc a b)` does not have
trivial radical. -/
theorem not_hasTrivialRadical_quasicrystalLie_Ioc [Nontrivial R] {a b : ℝ} (hab : 0 ≤ a * b)
    (hlt : a < b) :
    ¬ @LieAlgebra.HasTrivialRadical R (QuasicrystalLie R (Set.Ioc a b)) _
        (quasicrystalLieRingOfIoc hab) (quasicrystalLieAlgebraOfIoc hab) := by
  let _instWin : IsLieAcceptanceWindow (Set.Ioc a b) :=
    isLieAcceptanceWindow_Ioc_of_nonneg_mul hab
  rcases mul_nonneg_iff.mp hab with ⟨ha, _⟩ | ⟨_, hb⟩
  · have hc_lt : max a (b / 2) < b := max_lt hlt (by linarith [lt_of_le_of_lt ha hlt])
    obtain ⟨z, hz⟩ := exists_mem_dirichletStar_Ioo hc_lt
    exact not_hasTrivialRadical_of_subwindow (Set.Ioc (max a (b / 2)) b)
      (fun x hx y hy hsum ↦ ⟨by linarith [ha.trans hx.1.le, hy.1], hsum.2⟩)
      (fun u hu v hv _ hmem ↦ by
        linarith [(le_max_right a (b / 2)).trans_lt hu.1,
          (le_max_right a (b / 2)).trans_lt hv.1, hmem.2])
      (fun _ hx ↦ ⟨(le_max_left a (b / 2)).trans_lt hx.1, hx.2⟩)
      (Set.Ioo_subset_Ioc_self hz)
  · have hd_gt : a < min b (a / 2) := lt_min hlt (by linarith [lt_of_lt_of_le hlt hb])
    obtain ⟨z, hz⟩ := exists_mem_dirichletStar_Ioo hd_gt
    exact not_hasTrivialRadical_of_subwindow (Set.Ioc a (min b (a / 2)))
      (fun x hx y hy hsum ↦ ⟨hsum.1, by linarith [hx.2.trans hb, hy.2]⟩)
      (fun u hu v hv _ hmem ↦ by
        linarith [hu.2.trans (min_le_right b (a / 2)),
          hv.2.trans (min_le_right b (a / 2)), hmem.1])
      (fun _ hx ↦ ⟨hx.1, hx.2.trans (min_le_left b (a / 2))⟩)
      (Set.Ioo_subset_Ioc_self hz)

/-- For any nontrivial commutative `DirichletInt`-algebra `R` and any half-open interval
`Set.Ioc a b` with `0 ≤ a * b` and `a < b`, `QuasicrystalLie R (Set.Ioc a b)` is not
semisimple. -/
theorem not_isSemisimple_quasicrystalLie_Ioc [Nontrivial R] {a b : ℝ} (hab : 0 ≤ a * b)
    (hlt : a < b) :
    ¬ @LieAlgebra.IsSemisimple R (QuasicrystalLie R (Set.Ioc a b)) _
        (quasicrystalLieRingOfIoc hab) (quasicrystalLieAlgebraOfIoc hab) := by
  let _instWin : IsLieAcceptanceWindow (Set.Ioc a b) :=
    isLieAcceptanceWindow_Ioc_of_nonneg_mul hab
  intro hss
  have hrad : LieAlgebra.HasTrivialRadical R (QuasicrystalLie R (Set.Ioc a b)) := inferInstance
  exact not_hasTrivialRadical_quasicrystalLie_Ioc hab hlt hrad

/-- The canonical Fibonacci-chain quasicrystal Lie algebra `QuasicrystalLie ℝ (Set.Icc 0 1)` is
not semisimple. -/
theorem not_isSemisimple_quasicrystalLie_Icc_zero_one :
    ¬ LieAlgebra.IsSemisimple ℝ (QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)) :=
  not_isSemisimple_quasicrystalLie_Icc (by norm_num)
    ⟨0, QuasicrystalLie.zero_mem_fibModelSet_Icc_zero_one⟩

/-- The canonical Fibonacci-chain quasicrystal Lie algebra `QuasicrystalLie ℝ (Set.Icc 0 1)` is
nontrivial. -/
theorem nontrivial_quasicrystalLie_Icc_zero_one :
    Nontrivial (QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)) :=
  QuasicrystalLie.nontrivial_of_nonempty ⟨0, QuasicrystalLie.zero_mem_fibModelSet_Icc_zero_one⟩

/-- The standard Fibonacci-chain quasicrystal Lie algebra `QuasicrystalLie ℝ (Set.Ioc 0 1)` is
nontrivial. -/
theorem nontrivial_quasicrystalLie_Ioc_zero_one :
    Nontrivial (QuasicrystalLie ℝ (Set.Ioc (0 : ℝ) 1)) :=
  QuasicrystalLie.nontrivial_of_nonempty
    ⟨1, mem_fibModelSet_iff.mpr (by rw [map_one, map_one]; exact ⟨zero_lt_one, le_rfl⟩)⟩

/-- Direct Jacobi identity on `QuasicrystalLie R (Set.Icc a b)` whenever `0 ≤ a * b`. -/
theorem quasicrystalLie_jacobi_Icc {a b : ℝ} (hab : 0 ≤ a * b)
    (u v w : QuasicrystalLie R (Set.Icc a b)) :
    ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅w, u⁆⁆ + ⁅w, ⁅u, v⁆⁆ = 0 := by
  let _instWin : IsLieAcceptanceWindow (Set.Icc a b) :=
    isLieAcceptanceWindow_Icc_of_nonneg_mul hab
  exact quasicrystalLie_jacobi u v w

end IdealsPart2

section DefectAndInclusion

open QuasicrystalLie

/-- Origin defect tile of length `1` surrounded by tiles of length `τ = Real.goldenRatio` in
`fibModelSet (Set.Icc 0 1)`. -/
theorem defect_chain_origin_tile_length :
    ((-dirichletTau : DirichletInt) ∈ fibModelSet (Set.Icc (0 : ℝ) 1) ∧
      (0 : DirichletInt) ∈ fibModelSet (Set.Icc (0 : ℝ) 1) ∧
      (1 : DirichletInt) ∈ fibModelSet (Set.Icc (0 : ℝ) 1) ∧
      (1 + dirichletTau : DirichletInt) ∈ fibModelSet (Set.Icc (0 : ℝ) 1)) ∧
      (dirichletToReal (-dirichletTau) < dirichletToReal (0 : DirichletInt) ∧
        dirichletToReal (0 : DirichletInt) < dirichletToReal (1 : DirichletInt) ∧
        dirichletToReal (1 : DirichletInt) < dirichletToReal (1 + dirichletTau)) ∧
      dirichletToReal ((0 : DirichletInt) - (-dirichletTau)) = Real.goldenRatio ∧
      dirichletToReal ((1 : DirichletInt) - 0) = 1 ∧
      dirichletToReal ((1 + dirichletTau) - 1) = Real.goldenRatio := by
  have h1_lt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have h_lt2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hneg : (-dirichletTau : DirichletInt) ∈ fibModelSet (Set.Icc (0 : ℝ) 1) := by
    rw [mem_fibModelSet_iff, map_neg, dirichletStar_dirichletTau, map_neg, map_sub, map_one,
      dirichletToReal_dirichletTau]
    exact ⟨by linarith, by linarith⟩
  have h1tau : (1 + dirichletTau : DirichletInt) ∈ fibModelSet (Set.Icc (0 : ℝ) 1) := by
    rw [mem_fibModelSet_iff, map_add, map_one, dirichletStar_dirichletTau, map_add, map_one,
      map_sub, map_one, dirichletToReal_dirichletTau]
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨hneg, QuasicrystalLie.zero_mem_fibModelSet_Icc_zero_one,
    QuasicrystalLie.one_mem_fibModelSet_Icc_zero_one, h1tau⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [map_neg, map_zero, dirichletToReal_dirichletTau]; linarith
  · rw [map_zero, map_one]; norm_num
  · rw [map_add, map_one, dirichletToReal_dirichletTau]; linarith
  · rw [zero_sub, neg_neg, dirichletToReal_dirichletTau]
  · rw [sub_zero, map_one]
  · rw [add_sub_cancel_left, dirichletToReal_dirichletTau]

/-- Reflection symmetry of $\mathcal{F}([0, 1])$ under `x ↦ 1 - x`, since `(1 - x)* = 1 - x*`. -/
theorem one_sub_mem_fibModelSet_Icc_zero_one_iff (x : DirichletInt) :
    1 - x ∈ fibModelSet (Set.Icc (0 : ℝ) 1) ↔ x ∈ fibModelSet (Set.Icc (0 : ℝ) 1) := by
  rw [mem_fibModelSet_iff, mem_fibModelSet_iff, map_sub, map_one, map_sub, map_one,
    Set.mem_Icc, Set.mem_Icc]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The involution `x ↦ 1 - x` reflects `dirichletToReal x` across `1 / 2`. -/
theorem dirichletToReal_one_sub_sub_half (x : DirichletInt) :
    dirichletToReal (1 - x) - 1 / 2 = -(dirichletToReal x - 1 / 2) := by
  rw [map_sub, map_one]
  ring

/-- Real-line strict monotonicity of $\mathcal{F}_{1,0}$: consecutive steps increase by
`τ = Real.goldenRatio` or `τ ^ 2`. -/
theorem fibExplicit_one_zero_strictMono_real :
    StrictMono (fun m : ℤ ↦ dirichletToReal (fibExplicit 1 0 m)) := by
  refine strictMono_int_of_lt_succ fun m ↦ ?_
  have hsub : dirichletToReal (fibExplicit 1 0 (m + 1)) - dirichletToReal (fibExplicit 1 0 m) =
      dirichletToReal (fibExplicit 1 0 (m + 1) - fibExplicit 1 0 m) := (map_sub _ _ _).symm
  rcases fibExplicit_succ_sub_goldenRatio 1 0 m with h1 | h2
  · rw [h1] at hsub; linarith [Real.goldenRatio_pos]
  · rw [h2] at hsub; linarith [pow_pos Real.goldenRatio_pos 2]

private lemma dirichletToReal_fibExplicit_one_zero_neg_one_lt_zero :
    dirichletToReal (fibExplicit 1 0 (-1)) < 0 := by
  have h1 : (1 : ℝ) / Real.goldenRatio < 1 :=
    (div_lt_one Real.goldenRatio_pos).mpr Real.one_lt_goldenRatio
  have h0 : 0 < (1 : ℝ) / Real.goldenRatio := div_pos zero_lt_one Real.goldenRatio_pos
  have hfl : ⌊((-1 : ℤ) : ℝ) / Real.goldenRatio + 1⌋ = 0 := by
    rw [Int.floor_eq_iff]
    push_cast
    rw [neg_div]
    exact ⟨by linarith, by linarith⟩
  rw [dirichletToReal_apply, fibExplicit_re, fibExplicit_im, hfl]
  push_cast
  linarith [Real.goldenRatio_pos]

private lemma dirichletToReal_fibExplicit_one_zero_zero_pos :
    0 < dirichletToReal (fibExplicit 1 0 0) := by
  rw [dirichletToReal_apply, fibExplicit_re, fibExplicit_im]
  simp

/-- Characterization of negative real coordinates along $\mathcal{F}_{1,0}$:
`dirichletToReal (fibExplicit 1 0 m) < 0` if and only if `m ≤ -1`. -/
theorem fibExplicit_one_zero_lt_zero_iff (m : ℤ) :
    dirichletToReal (fibExplicit 1 0 m) < 0 ↔ m ≤ -1 := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hge
    have h0m : (0 : ℤ) ≤ m := by omega
    have hle := fibExplicit_one_zero_strictMono_real.monotone h0m
    linarith [dirichletToReal_fibExplicit_one_zero_zero_pos]
  · have hle := fibExplicit_one_zero_strictMono_real.monotone hm
    linarith [dirichletToReal_fibExplicit_one_zero_neg_one_lt_zero]

/-- Characterization of positive real coordinates along $\mathcal{F}_{1,0}$:
`0 < dirichletToReal (fibExplicit 1 0 m)` if and only if `0 ≤ m`, placing the defect coordinate
`0` strictly between `fibExplicit 1 0 (-1) = -τ` and `fibExplicit 1 0 0 = 1`. -/
theorem fibExplicit_one_zero_pos_iff (m : ℤ) :
    0 < dirichletToReal (fibExplicit 1 0 m) ↔ 0 ≤ m := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hlt
    have hm1 : m ≤ -1 := by omega
    have hle := fibExplicit_one_zero_strictMono_real.monotone hm1
    linarith [dirichletToReal_fibExplicit_one_zero_neg_one_lt_zero]
  · have hle := fibExplicit_one_zero_strictMono_real.monotone hm
    linarith [dirichletToReal_fibExplicit_one_zero_zero_pos]

private lemma subwindowIncl_map_lie_gen (R : Type*) [CommRing R] [Algebra DirichletInt R]
    {c : ℝ} (hc : 0 ≤ c) (x y : fibModelSet (Set.Icc c 1)) :
    let f : fibModelSet (Set.Icc c 1) → fibModelSet (Set.Icc (0 : ℝ) 1) := fun z ↦
      ⟨z.1, mem_fibModelSet_iff.mpr
        ⟨hc.trans (mem_fibModelSet_iff.mp z.2).1, (mem_fibModelSet_iff.mp z.2).2⟩⟩
    QuasicrystalLie.ofFinsupp
        ((⁅(gen x : QuasicrystalLie R (Set.Icc c 1)), gen y⁆ :
          QuasicrystalLie R (Set.Icc c 1)).toFinsupp.mapDomain f) =
      ⁅QuasicrystalLie.ofFinsupp
          ((gen x : QuasicrystalLie R (Set.Icc c 1)).toFinsupp.mapDomain f),
        QuasicrystalLie.ofFinsupp
          ((gen y : QuasicrystalLie R (Set.Icc c 1)).toFinsupp.mapDomain f)⁆ := by
  intro f
  have hgx : QuasicrystalLie.ofFinsupp
      ((gen x : QuasicrystalLie R (Set.Icc c 1)).toFinsupp.mapDomain f) = gen (f x) := by
    rw [QuasicrystalLie.toFinsupp_gen, Finsupp.mapDomain_single,
      QuasicrystalLie.ofFinsupp_single, one_smul]
  have hgy : QuasicrystalLie.ofFinsupp
      ((gen y : QuasicrystalLie R (Set.Icc c 1)).toFinsupp.mapDomain f) = gen (f y) := by
    rw [QuasicrystalLie.toFinsupp_gen, Finsupp.mapDomain_single,
      QuasicrystalLie.ofFinsupp_single, one_smul]
  rw [hgx, hgy]
  by_cases hsum : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Set.Icc c 1
  · have hsum0 : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hc.trans hsum.1, hsum.2⟩
    rw [bracket_gen_of_mem x y hsum, bracket_gen_of_mem _ _ hsum0, toFinsupp_smul,
      toFinsupp_gen, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, ofFinsupp_smul,
      ofFinsupp_single, one_smul]
  · have hx := mem_fibModelSet_iff.mp x.2
    have hy := mem_fibModelSet_iff.mp y.2
    have hge : c ≤ dirichletToReal (dirichletStar (x.1 + y.1)) := by
      rw [map_add, map_add]; linarith [hx.1, hy.1]
    have hnot0 : dirichletToReal (dirichletStar (x.1 + y.1)) ∉ Set.Icc (0 : ℝ) 1 := by
      intro h0; exact hsum ⟨hge, h0.2⟩
    rw [bracket_gen_of_notMem x y hsum, bracket_gen_of_notMem _ _ hnot0, toFinsupp_zero,
      Finsupp.mapDomain_zero, ofFinsupp_zero]

private lemma subwindowIncl_map_lie_left (R : Type*) [CommRing R] [Algebra DirichletInt R]
    {c : ℝ} (hc : 0 ≤ c) (x : fibModelSet (Set.Icc c 1))
    (w : QuasicrystalLie R (Set.Icc c 1)) :
    let f : fibModelSet (Set.Icc c 1) → fibModelSet (Set.Icc (0 : ℝ) 1) := fun z ↦
      ⟨z.1, mem_fibModelSet_iff.mpr
        ⟨hc.trans (mem_fibModelSet_iff.mp z.2).1, (mem_fibModelSet_iff.mp z.2).2⟩⟩
    QuasicrystalLie.ofFinsupp
        ((⁅(gen x : QuasicrystalLie R (Set.Icc c 1)), w⁆ :
          QuasicrystalLie R (Set.Icc c 1)).toFinsupp.mapDomain f) =
      ⁅QuasicrystalLie.ofFinsupp
          ((gen x : QuasicrystalLie R (Set.Icc c 1)).toFinsupp.mapDomain f),
        QuasicrystalLie.ofFinsupp (w.toFinsupp.mapDomain f)⁆ := by
  intro f
  induction w using QuasicrystalLie.ind_quasicrystal with
  | h0 =>
    simp only [QuasicrystalLie.bracket_def, map_zero, toFinsupp_zero, Finsupp.mapDomain_zero,
      ofFinsupp_zero]
  | hsingle y b w ih =>
    rw [QuasicrystalLie.bracket_add, QuasicrystalLie.bracket_smul, toFinsupp_add, toFinsupp_smul,
      Finsupp.mapDomain_add, Finsupp.mapDomain_smul, ofFinsupp_add, ofFinsupp_smul,
      subwindowIncl_map_lie_gen R hc x y, ih, toFinsupp_add, toFinsupp_smul,
      Finsupp.mapDomain_add, Finsupp.mapDomain_smul, ofFinsupp_add, ofFinsupp_smul,
      QuasicrystalLie.bracket_add, QuasicrystalLie.bracket_smul]

private lemma subwindowIncl_map_lie (R : Type*) [CommRing R] [Algebra DirichletInt R]
    {c : ℝ} (hc : 0 ≤ c) (u v : QuasicrystalLie R (Set.Icc c 1)) :
    let f : fibModelSet (Set.Icc c 1) → fibModelSet (Set.Icc (0 : ℝ) 1) := fun z ↦
      ⟨z.1, mem_fibModelSet_iff.mpr
        ⟨hc.trans (mem_fibModelSet_iff.mp z.2).1, (mem_fibModelSet_iff.mp z.2).2⟩⟩
    QuasicrystalLie.ofFinsupp
        ((⁅u, v⁆ : QuasicrystalLie R (Set.Icc c 1)).toFinsupp.mapDomain f) =
      ⁅QuasicrystalLie.ofFinsupp (u.toFinsupp.mapDomain f),
        QuasicrystalLie.ofFinsupp (v.toFinsupp.mapDomain f)⁆ := by
  intro f
  induction u using QuasicrystalLie.ind_quasicrystal with
  | h0 =>
    simp only [QuasicrystalLie.bracket_def, map_zero, LinearMap.zero_apply, toFinsupp_zero,
      Finsupp.mapDomain_zero, ofFinsupp_zero]
  | hsingle x a u ih =>
    rw [QuasicrystalLie.add_bracket, QuasicrystalLie.smul_bracket, toFinsupp_add, toFinsupp_smul,
      Finsupp.mapDomain_add, Finsupp.mapDomain_smul, ofFinsupp_add, ofFinsupp_smul,
      subwindowIncl_map_lie_left R hc x v, ih, toFinsupp_add, toFinsupp_smul,
      Finsupp.mapDomain_add, Finsupp.mapDomain_smul, ofFinsupp_add, ofFinsupp_smul,
      QuasicrystalLie.add_bracket, QuasicrystalLie.smul_bracket]

/-- Canonical Lie-algebra inclusion `QuasicrystalLie R (Set.Icc c 1) →ₗ⁅R⁆
QuasicrystalLie R (Set.Icc 0 1)` for `0 ≤ c`. -/
@[expose] noncomputable def subwindowIncl (R : Type*) [CommRing R] [Algebra DirichletInt R]
    {c : ℝ} (hc : 0 ≤ c) :
    let _instWin : IsLieAcceptanceWindow (Set.Icc c 1) :=
      isLieAcceptanceWindow_Icc_of_nonneg_mul (by linarith : 0 ≤ c * 1)
    QuasicrystalLie R (Set.Icc c 1) →ₗ⁅R⁆ QuasicrystalLie R (Set.Icc (0 : ℝ) 1) :=
  let _instWin : IsLieAcceptanceWindow (Set.Icc c 1) :=
    isLieAcceptanceWindow_Icc_of_nonneg_mul (by linarith : 0 ≤ c * 1)
  { toFun := fun u ↦ QuasicrystalLie.ofFinsupp (u.toFinsupp.mapDomain fun z ↦
      ⟨z.1, mem_fibModelSet_iff.mpr
        ⟨hc.trans (Set.mem_Icc.mp (mem_fibModelSet_iff.mp z.2)).1,
          (Set.mem_Icc.mp (mem_fibModelSet_iff.mp z.2)).2⟩⟩)
    map_add' := fun u v ↦ by
      simp only [QuasicrystalLie.toFinsupp_add, Finsupp.mapDomain_add,
        QuasicrystalLie.ofFinsupp_add]
    map_smul' := fun r u ↦ by
      simp only [QuasicrystalLie.toFinsupp_smul, Finsupp.mapDomain_smul,
        QuasicrystalLie.ofFinsupp_smul, RingHom.id_apply]
    map_lie' := fun {u v} ↦ by exact subwindowIncl_map_lie R hc u v }

/-- Evaluation of `subwindowIncl R hc` on a basis generator `gen x`. -/
theorem subwindowIncl_apply_gen (R : Type*) [CommRing R] [Algebra DirichletInt R]
    {c : ℝ} (hc : 0 ≤ c) (x : fibModelSet (Set.Icc c 1)) :
    subwindowIncl R hc (QuasicrystalLie.gen x) =
      (QuasicrystalLie.gen ⟨x.1, mem_fibModelSet_iff.mpr
        ⟨hc.trans (Set.mem_Icc.mp (mem_fibModelSet_iff.mp x.2)).1,
          (Set.mem_Icc.mp (mem_fibModelSet_iff.mp x.2)).2⟩⟩ :
        QuasicrystalLie R (Set.Icc (0 : ℝ) 1)) := by
  let _instWin : IsLieAcceptanceWindow (Set.Icc c 1) :=
    isLieAcceptanceWindow_Icc_of_nonneg_mul (by linarith : 0 ≤ c * 1)
  change QuasicrystalLie.ofFinsupp
      ((QuasicrystalLie.gen x : QuasicrystalLie R (Set.Icc c 1)).toFinsupp.mapDomain _) = _
  rw [QuasicrystalLie.toFinsupp_gen, Finsupp.mapDomain_single, QuasicrystalLie.ofFinsupp_single,
    one_smul]

/-- `subwindowIncl R hc` is injective. -/
theorem subwindowIncl_injective (R : Type*) [CommRing R] [Algebra DirichletInt R]
    {c : ℝ} (hc : 0 ≤ c) : Function.Injective (subwindowIncl R hc) := by
  let _instWin : IsLieAcceptanceWindow (Set.Icc c 1) :=
    isLieAcceptanceWindow_Icc_of_nonneg_mul (by linarith : 0 ≤ c * 1)
  intro u v huv
  let f : fibModelSet (Set.Icc c 1) → fibModelSet (Set.Icc (0 : ℝ) 1) := fun z ↦
    ⟨z.1, mem_fibModelSet_iff.mpr
      ⟨hc.trans (Set.mem_Icc.mp (mem_fibModelSet_iff.mp z.2)).1,
        (Set.mem_Icc.mp (mem_fibModelSet_iff.mp z.2)).2⟩⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : fibModelSet (Set.Icc (0 : ℝ) 1) → DirichletInt) h)
  have huv' : QuasicrystalLie.ofFinsupp (u.toFinsupp.mapDomain f) =
      QuasicrystalLie.ofFinsupp (v.toFinsupp.mapDomain f) := huv
  rw [QuasicrystalLie.ofFinsupp_inj] at huv'
  exact QuasicrystalLie.toFinsupp_injective (Finsupp.mapDomain_injective hf huv')

/-- The range of `subwindowIncl R hc` as an `R`-submodule equals
`QuasicrystalLie.subwindowIdeal R c`. -/
theorem subwindowIncl_range_toSubmodule (R : Type*) [CommRing R] [Algebra DirichletInt R]
    {c : ℝ} (hc : 0 ≤ c) :
    let _instWin : IsLieAcceptanceWindow (Set.Icc c 1) :=
      isLieAcceptanceWindow_Icc_of_nonneg_mul (by linarith : 0 ≤ c * 1)
    (subwindowIncl R hc).range.toSubmodule =
      (QuasicrystalLie.subwindowIdeal R c :
        Submodule R (QuasicrystalLie R (Set.Icc (0 : ℝ) 1))) := by
  let _instWin : IsLieAcceptanceWindow (Set.Icc c 1) :=
    isLieAcceptanceWindow_Icc_of_nonneg_mul (by linarith : 0 ≤ c * 1)
  rw [LieHom.range_toSubmodule, QuasicrystalLie.subwindowIdeal_toSubmodule]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    change (subwindowIncl R hc u) ∈ Submodule.span R _
    induction u using QuasicrystalLie.ind_quasicrystal with
    | h0 => rw [map_zero]; exact Submodule.zero_mem _
    | hsingle x a u ih =>
      rw [map_add, map_smul, subwindowIncl_apply_gen]
      refine Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ?_)) ih
      exact ⟨_, x.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨QuasicrystalLie.gen ⟨x.1, hx⟩, ?_⟩
    change subwindowIncl R hc (QuasicrystalLie.gen ⟨x.1, hx⟩) = QuasicrystalLie.gen x
    rw [subwindowIncl_apply_gen]

/-- Joint non-vacuity witness for `QuasicrystalLie ℝ (Set.Icc 0 1)` and its proper nontrivial
abelian subwindow ideal `QuasicrystalLie.subwindowIdeal ℝ (1 / 2)`. -/
theorem quasicrystalLie_nonvacuity :
    Nontrivial (QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)) ∧
      ¬ IsLieAbelian (QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)) ∧
      ⊥ < QuasicrystalLie.subwindowIdeal ℝ (1 / 2) ∧
      QuasicrystalLie.subwindowIdeal ℝ (1 / 2) < ⊤ ∧
      IsLieAbelian (QuasicrystalLie.subwindowIdeal ℝ (1 / 2)) :=
  ⟨nontrivial_quasicrystalLie_Icc_zero_one,
    not_isLieAbelian_quasicrystalLie_Icc_zero_one,
    bot_lt_iff_ne_bot.mpr (QuasicrystalLie.subwindowIdeal_ne_bot (by norm_num)),
    lt_top_iff_ne_top.mpr (QuasicrystalLie.subwindowIdeal_ne_top (by norm_num)),
    QuasicrystalLie.isLieAbelian_subwindowIdeal (by norm_num)⟩

end DefectAndInclusion

end

end Papers.arxiv_2302_04044
