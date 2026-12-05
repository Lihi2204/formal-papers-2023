/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Brown, Carson Cheng, Tanner Jacobi,
   Maia Karpovich, Matthias Merzenich, David Raucci, Mitchell Riley, "Conway's Game of Life is
   Omniperiodic", arXiv:2312.02799 (v1), https://arxiv.org/abs/2312.02799v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2312_02799.GalleryLow
public import Papers.arxiv_2312_02799.GalleryMid
public import Papers.arxiv_2312_02799.GalleryMidHigh
public import Papers.arxiv_2312_02799.GalleryHigh
public import Papers.arxiv_2312_02799.GalleryTop

import Mathlib.Tactic.IntervalCases

/-!
# Gallery Finite Oscillators (`1 ≤ p ≤ 42`)

Aggregates the verified Gallery finite oscillators for all periods `1 ≤ p ≤ 42` in
`omniperiodicity.tex` (`arXiv:2312.02799v1`).

## Main declarations

* `Papers.arxiv_2312_02799.exists_isFiniteOscillator_gallery`: for every `1 ≤ p ≤ 42`,
  there exists a finite-support oscillator of `Dynamics.conwayLife` of exact minimal period `p`.

## Source correspondence

* Gallery (`lines 720–998` of `omniperiodicity.tex`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02799

/-- Every period `1 ≤ p ≤ 42` is realized by a finite oscillator from the Gallery. -/
theorem exists_isFiniteOscillator_gallery {p : ℕ} (hp1 : 1 ≤ p) (hp42 : p ≤ 42) :
    ∃ x, Dynamics.IsFiniteOscillator Dynamics.conwayLife x p := by
  interval_cases p
  · exact ⟨gallery1Config, isFiniteOscillator_gallery1⟩
  · exact ⟨gallery2Config, isFiniteOscillator_gallery2⟩
  · exact ⟨gallery3Config, isFiniteOscillator_gallery3⟩
  · exact ⟨gallery4Config, isFiniteOscillator_gallery4⟩
  · exact ⟨gallery5Config, isFiniteOscillator_gallery5⟩
  · exact ⟨gallery6Config, isFiniteOscillator_gallery6⟩
  · exact ⟨gallery7Config, isFiniteOscillator_gallery7⟩
  · exact ⟨gallery8Config, isFiniteOscillator_gallery8⟩
  · exact ⟨gallery9Config, isFiniteOscillator_gallery9⟩
  · exact ⟨gallery10Config, isFiniteOscillator_gallery10⟩
  · exact ⟨gallery11Config, isFiniteOscillator_gallery11⟩
  · exact ⟨gallery12Config, isFiniteOscillator_gallery12⟩
  · exact ⟨gallery13Config, isFiniteOscillator_gallery13⟩
  · exact ⟨gallery14Config, isFiniteOscillator_gallery14⟩
  · exact ⟨gallery15Config, isFiniteOscillator_gallery15⟩
  · exact ⟨gallery16Config, isFiniteOscillator_gallery16⟩
  · exact ⟨gallery17Config, isFiniteOscillator_gallery17⟩
  · exact ⟨gallery18Config, isFiniteOscillator_gallery18⟩
  · exact ⟨gallery19Config, isFiniteOscillator_gallery19⟩
  · exact ⟨gallery20Config, isFiniteOscillator_gallery20⟩
  · exact ⟨gallery21Config, isFiniteOscillator_gallery21⟩
  · exact ⟨gallery22Config, isFiniteOscillator_gallery22⟩
  · exact ⟨gallery23Config, isFiniteOscillator_gallery23⟩
  · exact ⟨gallery24Config, isFiniteOscillator_gallery24⟩
  · exact ⟨gallery25Config, isFiniteOscillator_gallery25⟩
  · exact ⟨gallery26Config, isFiniteOscillator_gallery26⟩
  · exact ⟨gallery27Config, isFiniteOscillator_gallery27⟩
  · exact ⟨gallery28Config, isFiniteOscillator_gallery28⟩
  · exact ⟨gallery29Config, isFiniteOscillator_gallery29⟩
  · exact ⟨gallery30Config, isFiniteOscillator_gallery30⟩
  · exact ⟨gallery31Config, isFiniteOscillator_gallery31⟩
  · exact ⟨gallery32Config, isFiniteOscillator_gallery32⟩
  · exact ⟨gallery33Config, isFiniteOscillator_gallery33⟩
  · exact ⟨gallery34Config, isFiniteOscillator_gallery34⟩
  · exact ⟨gallery35Config, isFiniteOscillator_gallery35⟩
  · exact ⟨gallery36Config, isFiniteOscillator_gallery36⟩
  · exact ⟨gallery37Config, isFiniteOscillator_gallery37⟩
  · exact ⟨gallery38Config, isFiniteOscillator_gallery38⟩
  · exact ⟨gallery39Config, isFiniteOscillator_gallery39⟩
  · exact ⟨gallery40Config, isFiniteOscillator_gallery40⟩
  · exact ⟨gallery41Config, isFiniteOscillator_gallery41⟩
  · exact ⟨gallery42Config, isFiniteOscillator_gallery42⟩

end Papers.arxiv_2312_02799
