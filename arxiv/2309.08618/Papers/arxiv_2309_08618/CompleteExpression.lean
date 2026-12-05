module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuyu Xiong, "Superpositioner -- A
   non-logical computation model", arXiv:2309.08618v1, https://arxiv.org/abs/2309.08618v1. Original
   paper copyright (c) 2023 Chuyu Xiong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08618.IntrinsicStructure
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Parameterized Boolean Functions and the Complete Expression Lemma (引理 4.5)

This module formalizes §4.2 of Chuyu Xiong, *"Superpositioner -- A non-logical computation model"*
(`arXiv:2309.08618v1`), under standard Lean axioms:

* **例 4.2 (`content.tex:255-259`)**: the parameterized Boolean function
  $\varphi(x_1, x_2, s) = x_1 \land (x_2 \oplus s)$, its parameter slices $x_1 \land x_2$ ($s = 0$)
  and $x_1 \land \neg x_2$ ($s = 1$), and its exact realization on `yinYangSuperpositioner` via
  reentry configurations $S = (1)$ and $S = (1, 2)$.
* **引理 4.5 (`lemma_4_5_complete_expression`, `content.tex:261-265`)**: every parameterized
  Boolean function $\varphi : B^M \times B^J \to B$ admits a scale $N$ (concretely $N = 2^J$),
  a superpositioner $C$ of scale $N$, and feed-in functions $g_1, \ldots, g_N : B^M \to B$ such
  that every parameter slice $\varphi(\cdot, p)$ is constructed as
  $C \diamond S_p \diamond (g_1, \ldots, g_N)$ for some reentry configuration $S_p$.
* **Sharpness of node-indexed readout (`not_forall_const_config_complete_expression`)**: a single
  unindexed configuration produces a single output Boolean function and therefore cannot separate
  distinct parameter slices, whereas indexing the readout node
  $i = \mathrm{equivFin}(p) \in \mathrm{Fin}\,2^J$ realizes all $2^J$ slices either via singleton
  reentry $S_p = (i)$ on `projectionSuperpositioner (2 ^ J)` or via node-$i$ zero readout
  `ExtendedReentrySeq.zero i` on any scale-$2^J$ superpositioner.
* **Non-vacuity (`exists_nontrivial_hosted_conceivingSpace`)**: an unconditional witness showing
  `ConceivingSpace.HostsSuperpositioner` is inhabited by a non-degenerate 3-bit conceiving space
  hosting `yinYangSuperpositioner` with distinct constructed functions.
-/

public section

namespace Papers.arxiv_2309_08618

open Cslib

/-- The parameterized Boolean function `φ(x_1, x_2, s) = x_1 ∧ (x_2 ⊕ s)` from 例 4.2
(`content.tex:255-257`). -/
@[expose]
def exampleParamAndXor : ParamBooleanFunction 2 1 :=
  fun x s ↦ x 0 && xor (x 1) (s 0)

/-- At parameter `s = 0` (`false`), `exampleParamAndXor` specializes to `x_1 ∧ x_2`
(例 4.2, `content.tex:256`). -/
@[simp]
theorem exampleParamAndXor_false (x : BitString 2) :
    exampleParamAndXor x ![false] = (x 0 && x 1) := by
  simp [exampleParamAndXor]

/-- At parameter `s = 1` (`true`), `exampleParamAndXor` specializes to `x_1 ∧ ¬x_2`
(例 4.2, `content.tex:256`). -/
@[simp]
theorem exampleParamAndXor_true (x : BitString 2) :
    exampleParamAndXor x ![true] = (x 0 && !(x 1)) := by
  cases h1 : x 1 <;> simp [exampleParamAndXor, h1]

/-- On `yinYangSuperpositioner`, reentry configuration `S = (1)` (`singleton 0`) realizes the
`s = 0` slice `x_1 ∧ x_2`, and `S = (1, 2)` (`ofPair 0 1`) realizes the `s = 1` slice
`x_1 ∧ ¬x_2`, so `yinYangSuperpositioner` completely expresses `exampleParamAndXor`
(`content.tex:259`). -/
theorem exampleParamAndXor_complete_expression_yinYang :
    ∀ s : BitString 1, ∃ S : ReentrySeq 2,
      yinYangSuperpositioner.construct S ![fun x ↦ x 0, fun x ↦ x 1] =
        fun x ↦ exampleParamAndXor x s := by
  intro s
  cases hs : s 0
  · refine ⟨ReentrySeq.singleton 0, ?_⟩
    ext x
    simp [exampleParamAndXor, hs]
  · refine ⟨ReentrySeq.ofPair 0 1, ?_⟩
    ext x
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [exampleParamAndXor, hs, h0, h1]

/-- Explicit `N = 2 ^ J` construction for 引理 4.5 (`content.tex:261-265`): using
`Cslib.BitString.equivFin J` to enumerate `B^J`, the projection superpositioner of scale `2 ^ J`
with feed-in functions `g_i(x) = φ(x, p_i)` expresses every parameter slice `φ(·, p)` via the
singleton reentry configuration `S_p = (equivFin J p)`. -/
theorem complete_expression_scale_two_pow {M J : ℕ} (φ : ParamBooleanFunction M J) :
    let feed : Fin (2 ^ J) → BooleanFunction M :=
      fun i x ↦ φ x ((BitString.equivFin J).symm i)
    ∀ p : BitString J,
      (projectionSuperpositioner (2 ^ J)).construct
        (ReentrySeq.singleton (BitString.equivFin J p)) feed = fun x ↦ φ x p := by
  intro feed p
  ext x
  simp [feed]

/-- **Lemma 4.5 (完全表达 / Complete Expression, `content.tex:261-263`)**: for every parameterized
Boolean function `φ : B^M × B^J → B`, there exist a scale `N`, a superpositioner `C` of scale `N`,
and feed-in functions `g : Fin N → BooleanFunction M` such that every parameter slice `x ↦ φ x p`
is constructed on `C` as `C.construct S_p g` for some reentry configuration `S_p : ReentrySeq N`. -/
theorem lemma_4_5_complete_expression {M J : ℕ} (φ : ParamBooleanFunction M J) :
    ∃ (N : ℕ) (C : Superpositioner N) (g : Fin N → BooleanFunction M),
      ∀ p : BitString J, ∃ S : ReentrySeq N,
        C.construct S g = fun x ↦ φ x p := by
  refine ⟨2 ^ J, projectionSuperpositioner (2 ^ J),
    fun i x ↦ φ x ((BitString.equivFin J).symm i), fun p ↦ ?_⟩
  exact ⟨ReentrySeq.singleton (BitString.equivFin J p), complete_expression_scale_two_pow φ p⟩

/-- Companion realization under `S = (0)` with node-indexed readout (`content.tex:264`): on
*arbitrary* `C : Superpositioner (2 ^ J)`, reading coordinate `i = BitString.equivFin J p` of the
identity map `F_0 = C ⋄ (0)` (`ExtendedReentrySeq.zero i`) recovers `x ↦ φ x p`. -/
theorem complete_expression_via_zero_readout {M J : ℕ} (φ : ParamBooleanFunction M J)
    (C : Superpositioner (2 ^ J)) :
    let feed : Fin (2 ^ J) → BooleanFunction M :=
      fun i x ↦ φ x ((BitString.equivFin J).symm i)
    ∀ p : BitString J,
      C.constructExt (.zero (BitString.equivFin J p)) feed = fun x ↦ φ x p := by
  intro feed p
  ext x
  simp [feed]

/-- Sharpness of node-indexed readout (`content.tex:264` formalization note): a single
parameter-independent configuration `cfg` produces only one constructed function, so if `φ` has two
distinct parameter slices `φ(·, p₁) ≠ φ(·, p₂)`, no single constant configuration `S_p = cfg` can
simultaneously equal both slices. -/
theorem not_forall_const_config_complete_expression {M J N : ℕ}
    {φ : ParamBooleanFunction M J} {p₁ p₂ : BitString J}
    (hne : (fun x ↦ φ x p₁) ≠ (fun x ↦ φ x p₂))
    (C : Superpositioner N) (feed : Fin N → BooleanFunction M) (cfg : ExtendedReentrySeq N) :
    ¬ ∀ p : BitString J, C.constructExt cfg feed = fun x ↦ φ x p := by
  intro hall
  exact hne ((hall p₁).symm.trans (hall p₂))

/-- Concrete witness that `exampleParamAndXor` has distinct slices at `![false]` and `![true]`,
confirming the hypotheses of `not_forall_const_config_complete_expression` are non-vacuous. -/
theorem exampleParamAndXor_slices_ne :
    (fun x ↦ exampleParamAndXor x ![false]) ≠ (fun x ↦ exampleParamAndXor x ![true]) := by
  intro h
  have hval := congrFun h ![true, true]
  simp [exampleParamAndXor] at hval

/-- Any parameterized Boolean function `φ` admits a conceiving space over `M` bits hosting the
scale-`2 ^ J` complete-expression superpositioner and containing every parameter slice `φ(·, p)`. -/
theorem exists_conceivingSpace_containing_all_slices {M J : ℕ} (φ : ParamBooleanFunction M J) :
    ∃ (C : Superpositioner (2 ^ J)) (feed : Fin (2 ^ J) → BooleanFunction M)
      (W : ConceivingSpace M),
      W.HostsSuperpositioner C feed ∧ ∀ p : BitString J, (fun x ↦ φ x p) ∈ W.functions := by
  let C := projectionSuperpositioner (2 ^ J)
  let feed : Fin (2 ^ J) → BooleanFunction M := fun i x ↦ φ x ((BitString.equivFin J).symm i)
  let W : ConceivingSpace M := ⟨C.constructedFunctions feed⟩
  refine ⟨C, feed, W, ?_, ?_⟩
  · rw [ConceivingSpace.hostsSuperpositioner_iff]
    exact ⟨fun i ↦ C.feed_mem_constructedFunctions feed i, Set.Subset.rfl⟩
  · intro p
    rw [← complete_expression_scale_two_pow φ p]
    exact C.construct_mem_constructedFunctions _ feed

/-- Unconditional non-degenerate witness for `ConceivingSpace.HostsSuperpositioner`: on `M = 3`
bits, `yinYangSuperpositioner` (`N = 2`) with non-constant feed-in functions `x_0 ∨ x_1` and
`x_1 ∧ x_2` generates a conceiving space containing distinct non-constant Boolean functions. -/
theorem exists_nontrivial_hosted_conceivingSpace :
    ∃ (W : ConceivingSpace 3) (feed : Fin 2 → BooleanFunction 3),
      W.HostsSuperpositioner yinYangSuperpositioner feed ∧
        feed 0 ≠ feed 1 ∧
        (fun _ ↦ false) ∈ W.functions ∧
        yinYangSuperpositioner.construct (ReentrySeq.singleton 0) feed ∈ W.functions ∧
        yinYangSuperpositioner.construct (ReentrySeq.singleton 0) feed ≠ fun _ ↦ false := by
  let feed : Fin 2 → BooleanFunction 3 := ![fun x ↦ x 0 || x 1, fun x ↦ x 1 && x 2]
  let W : ConceivingSpace 3 := ⟨yinYangSuperpositioner.constructedFunctions feed⟩
  refine ⟨W, feed, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ConceivingSpace.hostsSuperpositioner_iff]
    exact ⟨fun i ↦ yinYangSuperpositioner.feed_mem_constructedFunctions feed i, Set.Subset.rfl⟩
  · intro h
    have hval := congrFun h ![true, false, false]
    simp [feed] at hval
  · have hzero : yinYangSuperpositioner.construct (ReentrySeq.ofTriple 0 1 0) feed =
        fun _ ↦ false := by
      ext x
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
        simp [feed, h0, h1, h2]
    rw [← hzero]
    exact yinYangSuperpositioner.construct_mem_constructedFunctions _ feed
  · exact yinYangSuperpositioner.construct_mem_constructedFunctions _ feed
  · intro h
    have hval := congrFun h ![true, true, true]
    simp [feed] at hval

end Papers.arxiv_2309_08618
