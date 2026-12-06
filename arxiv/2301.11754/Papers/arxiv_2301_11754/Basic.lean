module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borzoo Rassouli, Deniz Gündüz,
   "Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy", arXiv:2301.11754
   (v1), https://arxiv.org/abs/2301.11754. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11754.InfoTheory

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Privacy Mechanisms and Carathéodory Cardinality Reduction

Full-data mechanisms $p_{U \mid XY}$ and public-data mechanisms $p_{U \mid Y}$, their induced
joint and marginal distributions, Markov-chain equivalence $X - Y - U$, alphabet-relabeling
invariance, and Carathéodory cardinality reduction to finite output alphabets
`Fin (Fintype.card (X × Y) + 3)` and `Fin (Fintype.card Y + 3)` for `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.fullJoint`, `Papers.arxiv_2301_11754.fullXU`,
  `Papers.arxiv_2301_11754.fullYU`, `Papers.arxiv_2301_11754.fullU`: induced joint and marginal
  PMFs under a full-data privacy mechanism $W : \mathcal{X} \times \mathcal{Y} \to
  \Delta(\mathcal{U})$.
- `Papers.arxiv_2301_11754.publicXYZ`, `Papers.arxiv_2301_11754.publicXU`,
  `Papers.arxiv_2301_11754.publicYU`, `Papers.arxiv_2301_11754.publicU`,
  `Papers.arxiv_2301_11754.isMarkovChain_publicXYZ`,
  `Papers.arxiv_2301_11754.exists_publicChannel_of_isMarkovChain`: induced distributions under a
  public-data mechanism $W : \mathcal{Y} \to \Delta(\mathcal{U})$ and correspondence with Markov
  chains $X - Y - U$.
- `Papers.arxiv_2301_11754.exists_fullChannel_fin_card`,
  `Papers.arxiv_2301_11754.exists_publicChannel_fin_card`: Carathéodory cardinality bounds on
  $\mathcal{U}$ preserving $(I(X; U), I(Y; U))$.

## Source correspondence

- Section I (`Notations`, `Eqs. (1)-(2)`): full-data and public-data channel models and alphabet
  cardinality reduction.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

private lemma pmfReal_map_fiber {α β : Type*} (f : α → β) (p : PMF α)
    (s : Finset α) (b : β) (hs : ∀ a, f a = b ↔ a ∈ s) :
    pmfReal (p.map f) b = ∑ a ∈ s, pmfReal p a := by
  classical
  rw [pmfReal_def, PMF.map_apply, tsum_eq_sum (s := s) fun a ha ↦
    ite_eq_right fun h ↦ ha ((hs a).1 h.symm)]
  rw [ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top])]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [ite_eq_left ((hs a).2 ha).symm, pmfReal_def]

/-- If the first marginal mass of `p` at `x` is zero, then `pmfReal p (x, y) = 0`. -/
lemma pmfReal_eq_zero_of_jointFst_eq_zero {X Y : Type*} (p : PMF (X × Y))
    {x : X} (hx : jointFst p x = 0) (y : Y) : pmfReal p (x, y) = 0 := by
  rw [jointFst_def, PMF.map_apply, tsum_eq_zero_iff] at hx
  have h0 := hx (x, y)
  simp only [↓reduceIte] at h0
  simp [pmfReal_def, h0]

/-- If the second marginal mass of `p` at `y` is zero, then `pmfReal p (x, y) = 0`. -/
lemma pmfReal_eq_zero_of_jointSnd_eq_zero {X Y : Type*} (p : PMF (X × Y))
    {y : Y} (hy : jointSnd p y = 0) (x : X) : pmfReal p (x, y) = 0 := by
  rw [jointSnd_def, PMF.map_apply, tsum_eq_zero_iff] at hy
  have h0 := hy (x, y)
  simp only [↓reduceIte] at h0
  simp [pmfReal_def, h0]

/-- Conditional second-coordinate PMF of `q : PMF (A × B)` given first coordinate `a`. -/
lemma pmfReal_map_snd_fiberCond {A B : Type*} (q : PMF (A × B)) (a : A)
    (ha : jointFst q a ≠ 0) (b : B) :
    pmfReal ((q.fiberCond Prod.fst a (by simpa [jointFst_def] using ha)).map Prod.snd) b =
      pmfReal q (a, b) / pmfReal (jointFst q) a := by
  classical
  rw [pmfReal_def, PMF.map_apply, tsum_eq_single (a, b) fun ⟨a', b'⟩ hne ↦ ?_]
  · rw [ite_eq_left rfl, PMF.fiberCond_apply, Set.indicator_of_mem (by simp),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv, pmfReal_def, pmfReal_def,
      jointFst_def]
  · by_cases hb : b' = b
    · have ha' : a' ≠ a := fun h ↦ hne (Prod.ext h hb)
      have h0 : (q.fiberCond Prod.fst a (by simpa [jointFst_def] using ha)) (a', b') = 0 := by
        simp [PMF.fiberCond_apply, ha']
      rw [ite_eq_left hb.symm, h0]
    · exact ite_eq_right fun h ↦ hb h.symm

/-! ### Full-Data and Public-Data Privacy Mechanisms -/

section Mechanisms

variable {X Y U V : Type*}

/-- Full-data joint PMF on `(X × Y) × U` induced by `pXY` and `W : X × Y → PMF U`. -/
@[nolint defsWithUnderscore]
def fullJoint (pXY : PMF (X × Y)) (W : X × Y → PMF U) : PMF ((X × Y) × U) :=
  channelJoint pXY W

/-- Definitional unfolding of `fullJoint`. -/
lemma fullJoint_def (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    fullJoint pXY W = channelJoint pXY W := by unfold fullJoint; rfl

/-- Induced `(X, U)` joint PMF under a full-data mechanism `W : X × Y → PMF U`. -/
@[nolint defsWithUnderscore]
def fullXU (pXY : PMF (X × Y)) (W : X × Y → PMF U) : PMF (X × U) :=
  (fullJoint pXY W).map fun t ↦ (t.1.1, t.2)

/-- Definitional unfolding of `fullXU`. -/
lemma fullXU_def (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    fullXU pXY W = (fullJoint pXY W).map fun t ↦ (t.1.1, t.2) := by unfold fullXU; rfl

/-- Induced `(Y, U)` joint PMF under a full-data mechanism `W : X × Y → PMF U`. -/
@[nolint defsWithUnderscore]
def fullYU (pXY : PMF (X × Y)) (W : X × Y → PMF U) : PMF (Y × U) :=
  (fullJoint pXY W).map fun t ↦ (t.1.2, t.2)

/-- Definitional unfolding of `fullYU`. -/
lemma fullYU_def (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    fullYU pXY W = (fullJoint pXY W).map fun t ↦ (t.1.2, t.2) := by unfold fullYU; rfl

/-- Induced marginal PMF of `U` under a full-data mechanism `W : X × Y → PMF U`. -/
@[nolint defsWithUnderscore]
def fullU (pXY : PMF (X × Y)) (W : X × Y → PMF U) : PMF U :=
  (fullJoint pXY W).map Prod.snd

/-- Definitional unfolding of `fullU`. -/
lemma fullU_def (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    fullU pXY W = (fullJoint pXY W).map Prod.snd := by unfold fullU; rfl

/-- Lift a public-data mechanism `W : Y → PMF U` to a full-data mechanism `(x, y) ↦ W y`. -/
@[nolint defsWithUnderscore]
def publicToFull (W : Y → PMF U) : X × Y → PMF U := fun z ↦ W z.2

/-- Pointwise evaluation of `publicToFull`. -/
@[simp] lemma publicToFull_apply (W : Y → PMF U) (x : X) (y : Y) :
    publicToFull W (x, y) = W y := by unfold publicToFull; rfl

/-- Public-data `(X, Y, U)` triple PMF induced by `pXY` and `W : Y → PMF U`. -/
@[nolint defsWithUnderscore]
def publicXYZ (pXY : PMF (X × Y)) (W : Y → PMF U) : PMF (X × Y × U) :=
  (fullJoint pXY (publicToFull W)).map fun t ↦ (t.1.1, t.1.2, t.2)

/-- Definitional unfolding of `publicXYZ`. -/
lemma publicXYZ_def (pXY : PMF (X × Y)) (W : Y → PMF U) :
    publicXYZ pXY W = (fullJoint pXY (publicToFull W)).map fun t ↦ (t.1.1, t.1.2, t.2) := by
  unfold publicXYZ; rfl

/-- Induced `(X, U)` joint PMF under a public-data mechanism `W : Y → PMF U`. -/
@[nolint defsWithUnderscore]
def publicXU (pXY : PMF (X × Y)) (W : Y → PMF U) : PMF (X × U) :=
  fullXU pXY (publicToFull W)

/-- Definitional unfolding of `publicXU`. -/
lemma publicXU_def (pXY : PMF (X × Y)) (W : Y → PMF U) :
    publicXU pXY W = fullXU pXY (publicToFull W) := by unfold publicXU; rfl

/-- Induced `(Y, U)` joint PMF under a public-data mechanism `W : Y → PMF U`. -/
@[nolint defsWithUnderscore]
def publicYU (pXY : PMF (X × Y)) (W : Y → PMF U) : PMF (Y × U) :=
  fullYU pXY (publicToFull W)

/-- Definitional unfolding of `publicYU`. -/
lemma publicYU_def (pXY : PMF (X × Y)) (W : Y → PMF U) :
    publicYU pXY W = fullYU pXY (publicToFull W) := by unfold publicYU; rfl

/-- Induced marginal PMF of `U` under a public-data mechanism `W : Y → PMF U`. -/
@[nolint defsWithUnderscore]
def publicU (pXY : PMF (X × Y)) (W : Y → PMF U) : PMF U :=
  fullU pXY (publicToFull W)

/-- Definitional unfolding of `publicU`. -/
lemma publicU_def (pXY : PMF (X × Y)) (W : Y → PMF U) :
    publicU pXY W = fullU pXY (publicToFull W) := by unfold publicU; rfl

/-- Pointwise real mass of `fullJoint pXY W`. -/
@[simp, grind =] lemma pmfReal_fullJoint (pXY : PMF (X × Y)) (W : X × Y → PMF U)
    (x : X) (y : Y) (u : U) :
    pmfReal (fullJoint pXY W) ((x, y), u) = pmfReal pXY (x, y) * pmfReal (W (x, y)) u :=
  pmfReal_channelJoint pXY W (x, y) u

/-- Pointwise real mass of `fullXU pXY W`. -/
@[simp, grind =] lemma pmfReal_fullXU [Fintype Y] (pXY : PMF (X × Y)) (W : X × Y → PMF U)
    (x : X) (u : U) :
    pmfReal (fullXU pXY W) (x, u) = ∑ y : Y, pmfReal pXY (x, y) * pmfReal (W (x, y)) u := by
  rw [fullXU, pmfReal_map_fiber (fun t : (X × Y) × U ↦ (t.1.1, t.2)) (fullJoint pXY W)
    ((Finset.univ : Finset Y).map
      ⟨fun y ↦ ((x, y), u), fun y₁ y₂ h ↦ (Prod.mk.inj (Prod.mk.inj h).1).2⟩) (x, u)
    (fun ⟨⟨a, b⟩, c⟩ ↦ ⟨fun h ↦ by cases h; exact Finset.mem_map.2 ⟨b, Finset.mem_univ b, rfl⟩,
      fun h ↦ by obtain ⟨y, _, hy⟩ := Finset.mem_map.1 h; cases hy; rfl⟩),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact pmfReal_fullJoint pXY W x y u

/-- Pointwise real mass of `fullYU pXY W`. -/
@[simp, grind =] lemma pmfReal_fullYU [Fintype X] (pXY : PMF (X × Y)) (W : X × Y → PMF U)
    (y : Y) (u : U) :
    pmfReal (fullYU pXY W) (y, u) = ∑ x : X, pmfReal pXY (x, y) * pmfReal (W (x, y)) u := by
  rw [fullYU, pmfReal_map_fiber (fun t : (X × Y) × U ↦ (t.1.2, t.2)) (fullJoint pXY W)
    ((Finset.univ : Finset X).map
      ⟨fun x ↦ ((x, y), u), fun x₁ x₂ h ↦ (Prod.mk.inj (Prod.mk.inj h).1).1⟩) (y, u)
    (fun ⟨⟨a, b⟩, c⟩ ↦ ⟨fun h ↦ by cases h; exact Finset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩,
      fun h ↦ by obtain ⟨x, _, hx⟩ := Finset.mem_map.1 h; cases hx; rfl⟩),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact pmfReal_fullJoint pXY W x y u

/-- Pointwise real mass of `fullU pXY W`. -/
@[simp, grind =] lemma pmfReal_fullU [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    (W : X × Y → PMF U) (u : U) :
    pmfReal (fullU pXY W) u = ∑ x : X, ∑ y : Y, pmfReal pXY (x, y) * pmfReal (W (x, y)) u := by
  have h : fullU pXY W = jointSnd (fullXU pXY W) := by
    rw [fullU, jointSnd_def, fullXU, PMF.map_comp]; rfl
  rw [h, pmfReal_jointSnd]
  exact Finset.sum_congr rfl fun x _ ↦ pmfReal_fullXU pXY W x u

/-- Pointwise real mass of `publicXYZ pXY W`. -/
@[simp, grind =] lemma pmfReal_publicXYZ (pXY : PMF (X × Y)) (W : Y → PMF U)
    (x : X) (y : Y) (u : U) :
    pmfReal (publicXYZ pXY W) (x, y, u) = pmfReal pXY (x, y) * pmfReal (W y) u := by
  let e : (X × Y) × U ≃ X × Y × U := Equiv.prodAssoc X Y U
  have hmap : publicXYZ pXY W = (fullJoint pXY (publicToFull W)).map e := by
    unfold publicXYZ; rfl
  rw [hmap, pmfReal_map_equiv]
  exact pmfReal_fullJoint pXY (publicToFull W) x y u

/-- Pointwise real mass of `publicXU pXY W`. -/
@[simp, grind =] lemma pmfReal_publicXU [Fintype Y] (pXY : PMF (X × Y)) (W : Y → PMF U)
    (x : X) (u : U) :
    pmfReal (publicXU pXY W) (x, u) = ∑ y : Y, pmfReal pXY (x, y) * pmfReal (W y) u :=
  pmfReal_fullXU pXY (publicToFull W) x u

/-- Pointwise real mass of `publicYU pXY W`. -/
@[simp, grind =] lemma pmfReal_publicYU (pXY : PMF (X × Y)) (W : Y → PMF U)
    (y : Y) (u : U) :
    pmfReal (publicYU pXY W) (y, u) = pmfReal (jointSnd pXY) y * pmfReal (W y) u := by
  have h : publicYU pXY W = channelJoint (jointSnd pXY) W := by
    rw [publicYU_def, fullYU_def, fullJoint_def, jointSnd_def, channelJoint_def, channelJoint_def,
      PMF.map_bind, PMF.bind_map]
    simp_rw [PMF.map_comp]
    rfl
  rw [h, pmfReal_channelJoint]

/-- Pointwise real mass of `publicU pXY W`. -/
@[simp, grind =] lemma pmfReal_publicU [Fintype Y] (pXY : PMF (X × Y))
    (W : Y → PMF U) (u : U) :
    pmfReal (publicU pXY W) u = ∑ y : Y, pmfReal (jointSnd pXY) y * pmfReal (W y) u := by
  have h : publicU pXY W = jointSnd (publicYU pXY W) := by
    rw [publicU_def, fullU_def, publicYU_def, fullYU_def, jointSnd_def, PMF.map_comp]; rfl
  rw [h, pmfReal_jointSnd]
  exact Finset.sum_congr rfl fun y _ ↦ pmfReal_publicYU pXY W y u

/-- First marginal of `fullXU pXY W` equals $p_X$. -/
@[simp] lemma jointFst_fullXU (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    jointFst (fullXU pXY W) = jointFst pXY := by
  have h : jointFst (fullXU pXY W) = (jointFst (channelJoint pXY W)).map Prod.fst := by
    rw [jointFst_def, fullXU_def, fullJoint_def, jointFst_def, PMF.map_comp, PMF.map_comp]; rfl
  rw [h, jointFst_channelJoint, ← jointFst_def]

/-- Second marginal of `fullXU pXY W` equals `fullU pXY W`. -/
@[simp] lemma jointSnd_fullXU (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    jointSnd (fullXU pXY W) = fullU pXY W := by
  rw [jointSnd_def, fullU, fullXU, PMF.map_comp]; rfl

/-- First marginal of `fullYU pXY W` equals $p_Y$. -/
@[simp] lemma jointFst_fullYU (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    jointFst (fullYU pXY W) = jointSnd pXY := by
  have h : jointFst (fullYU pXY W) = (jointFst (channelJoint pXY W)).map Prod.snd := by
    rw [jointFst_def, fullYU_def, fullJoint_def, jointFst_def, PMF.map_comp, PMF.map_comp]; rfl
  rw [h, jointFst_channelJoint, ← jointSnd_def]

/-- Second marginal of `fullYU pXY W` equals `fullU pXY W`. -/
@[simp] lemma jointSnd_fullYU (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    jointSnd (fullYU pXY W) = fullU pXY W := by
  rw [jointSnd_def, fullU, fullYU, PMF.map_comp]; rfl

/-- First marginal of `publicXU pXY W` equals $p_X$. -/
@[simp] lemma jointFst_publicXU (pXY : PMF (X × Y)) (W : Y → PMF U) :
    jointFst (publicXU pXY W) = jointFst pXY :=
  jointFst_fullXU pXY (publicToFull W)

/-- Second marginal of `publicXU pXY W` equals `publicU pXY W`. -/
@[simp] lemma jointSnd_publicXU (pXY : PMF (X × Y)) (W : Y → PMF U) :
    jointSnd (publicXU pXY W) = publicU pXY W :=
  jointSnd_fullXU pXY (publicToFull W)

/-- First marginal of `publicYU pXY W` equals $p_Y$. -/
@[simp] lemma jointFst_publicYU (pXY : PMF (X × Y)) (W : Y → PMF U) :
    jointFst (publicYU pXY W) = jointSnd pXY :=
  jointFst_fullYU pXY (publicToFull W)

/-- Second marginal of `publicYU pXY W` equals `publicU pXY W`. -/
@[simp] lemma jointSnd_publicYU (pXY : PMF (X × Y)) (W : Y → PMF U) :
    jointSnd (publicYU pXY W) = publicU pXY W :=
  jointSnd_fullYU pXY (publicToFull W)

/-- Any public-data mechanism `W : Y → PMF U` induces a Markov chain $X - Y - U$. -/
lemma isMarkovChain_publicXYZ (pXY : PMF (X × Y)) (W : Y → PMF U) :
    IsMarkovChain (publicXYZ pXY W) := by
  rw [isMarkovChain_def]
  intro x y u
  have hxy : tripleXY (publicXYZ pXY W) = pXY := by
    have h1 : tripleXY (publicXYZ pXY W) = jointFst (channelJoint pXY (publicToFull W)) := by
      rw [tripleXY_def, publicXYZ_def, fullJoint_def, jointFst_def, PMF.map_comp]; rfl
    rw [h1, jointFst_channelJoint]
  have hy : tripleY (publicXYZ pXY W) = jointSnd pXY := by
    have h1 : tripleY (publicXYZ pXY W) = jointSnd (tripleXY (publicXYZ pXY W)) := by
      rw [tripleY_def, jointSnd_def, tripleXY_def, PMF.map_comp]; rfl
    rw [h1, hxy]
  have hyu : tripleYZ (publicXYZ pXY W) = publicYU pXY W := by
    rw [tripleYZ_def, publicXYZ_def, publicYU_def, fullYU_def, PMF.map_comp]; rfl
  rw [pmfReal_publicXYZ, hxy, hy, hyu, pmfReal_publicYU]
  ring

/-- Conversely, every Markov chain $X - Y - U$ with $(X, Y)$-marginal `pXY` arises from a
public-data channel `W : Y → PMF U` with identical `(X, U)` and `(Y, U)` marginals. -/
lemma exists_publicChannel_of_isMarkovChain [Finite X] [Finite Y] [Finite U] [Nonempty U]
    {pXYU : PMF (X × Y × U)} (hmc : IsMarkovChain pXYU) :
    ∃ W : Y → PMF U,
      publicXU (tripleXY pXYU) W = tripleXZ pXYU ∧
      publicYU (tripleXY pXYU) W = tripleYZ pXYU := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  cases nonempty_fintype U
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hsnd_yz : jointSnd ((tripleYZ pXYU).map Prod.swap) = tripleY pXYU := by
    refine pmf_ext_real fun y ↦ ?_
    have hswap : (tripleYZ pXYU).map Prod.swap =
        (tripleYZ pXYU).map (Equiv.prodComm (α := Y) (β := U)) := rfl
    rw [pmfReal_jointSnd, pmfReal_tripleY]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hswap, pmfReal_map_equiv, pmfReal_tripleYZ]
    rfl
  let W : Y → PMF U := fun y ↦
    if hy : tripleY pXYU y ≠ 0 then
      condPMF ((tripleYZ pXYU).map Prod.swap) y (hsnd_yz ▸ hy)
    else PMF.pure u₀
  have hW_val : ∀ y (hy : tripleY pXYU y ≠ 0) u,
      pmfReal (W y) u = pmfReal (tripleYZ pXYU) (y, u) / pmfReal (tripleY pXYU) y := by
    intro y hy u
    simp only [W, dite_eq_left hy, pmfReal_condPMF]
    have hswap : (tripleYZ pXYU).map Prod.swap =
        (tripleYZ pXYU).map (Equiv.prodComm (α := Y) (β := U)) := rfl
    rw [hswap, pmfReal_map_equiv]
    congr 1
    rw [← hswap, hsnd_yz]
  have hsnd_xy : jointSnd (tripleXY pXYU) = tripleY pXYU :=
    pmf_ext_real fun y ↦ by simp
  refine ⟨W, pmf_ext_real fun ⟨x, u⟩ ↦ ?_, pmf_ext_real fun ⟨y, u⟩ ↦ ?_⟩
  · rw [pmfReal_publicXU, pmfReal_tripleXZ]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hmc' := (isMarkovChain_def pXYU).1 hmc x y u
    by_cases hy : tripleY pXYU y = 0
    · have hxy0 : pmfReal (tripleXY pXYU) (x, y) = 0 :=
        pmfReal_eq_zero_of_jointSnd_eq_zero (tripleXY pXYU) (hsnd_xy ▸ hy) x
      have hxyz0 : pmfReal pXYU (x, y, u) = 0 := by
        have hle : pmfReal pXYU (x, y, u) ≤ ∑ u' : U, pmfReal pXYU (x, y, u') :=
          Finset.single_le_sum (f := fun u' ↦ pmfReal pXYU (x, y, u'))
            (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ u)
        rw [← pmfReal_tripleXY, hxy0] at hle
        exact le_antisymm hle (pmfReal_nonneg _ _)
      rw [hxy0, zero_mul, hxyz0]
    · have hyr : 0 < pmfReal (tripleY pXYU) y := (pmfReal_pos_iff _ _).2 hy
      rw [hW_val y hy u, mul_div_assoc', ← hmc', mul_div_cancel_right₀ _ hyr.ne']
  · rw [pmfReal_publicYU, hsnd_xy]
    by_cases hy : tripleY pXYU y = 0
    · have hyr : pmfReal (tripleY pXYU) y = 0 := (pmfReal_eq_zero_iff _ _).2 hy
      have hfst_yz : jointFst (tripleYZ pXYU) = tripleY pXYU :=
        pmf_ext_real fun y ↦ by
          rw [pmfReal_jointFst, pmfReal_tripleY]
          simp_rw [pmfReal_tripleYZ]
          exact Finset.sum_comm
      have hyu0 : pmfReal (tripleYZ pXYU) (y, u) = 0 :=
        pmfReal_eq_zero_of_jointFst_eq_zero (tripleYZ pXYU) (hfst_yz ▸ hy) u
      rw [hyr, zero_mul, hyu0]
    · have hyr : 0 < pmfReal (tripleY pXYU) y := (pmfReal_pos_iff _ _).2 hy
      rw [hW_val y hy u, mul_div_cancel₀ _ hyr.ne']

/-- Relabeling the output alphabet `U` along `e : U ≃ V` preserves full-data `I(X; U)` and
`I(Y; U)`. -/
lemma mutualInfo2_full_map_equiv [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) (e : U ≃ V) :
    mutualInfo2 (fullXU pXY fun z ↦ (W z).map e) = mutualInfo2 (fullXU pXY W) ∧
      mutualInfo2 (fullYU pXY fun z ↦ (W z).map e) = mutualInfo2 (fullYU pXY W) := by
  have h1 : (fullXU pXY fun z ↦ (W z).map e) =
      (fullXU pXY W).map (Equiv.prodCongr (Equiv.refl X) e) := by
    refine pmf_ext_real fun ⟨x, v⟩ ↦ ?_
    rw [pmfReal_map_equiv, pmfReal_fullXU, pmfReal_fullXU]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [pmfReal_map_equiv]
  have h2 : (fullYU pXY fun z ↦ (W z).map e) =
      (fullYU pXY W).map (Equiv.prodCongr (Equiv.refl Y) e) := by
    refine pmf_ext_real fun ⟨y, v⟩ ↦ ?_
    rw [pmfReal_map_equiv, pmfReal_fullYU, pmfReal_fullYU]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [pmfReal_map_equiv]
  rw [h1, h2, mutualInfo2_map_prodCongr, mutualInfo2_map_prodCongr]
  exact ⟨rfl, rfl⟩

/-- Relabeling the output alphabet `U` along `e : U ≃ V` preserves public-data `I(X; U)` and
`I(Y; U)`. -/
lemma mutualInfo2_public_map_equiv [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (pXY : PMF (X × Y)) (W : Y → PMF U) (e : U ≃ V) :
    mutualInfo2 (publicXU pXY fun y ↦ (W y).map e) = mutualInfo2 (publicXU pXY W) ∧
      mutualInfo2 (publicYU pXY fun y ↦ (W y).map e) = mutualInfo2 (publicYU pXY W) :=
  mutualInfo2_full_map_equiv pXY (publicToFull W) e

/-- Identity public mechanism `y ↦ PMF.pure y` achieves `(I(X; Y), H(Y))`. -/
lemma mutualInfo2_id_public [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 (publicXU pXY (fun y : Y ↦ PMF.pure y)) = mutualInfo2 pXY ∧
      mutualInfo2 (publicYU pXY (fun y : Y ↦ PMF.pure y)) = entropy2 (jointSnd pXY) := by
  let W_id : Y → PMF Y := fun y ↦ PMF.pure y
  have hXU : publicXU pXY W_id = pXY := by
    refine pmf_ext_real fun ⟨x, y⟩ ↦ ?_
    rw [pmfReal_publicXU, Finset.sum_eq_single y (fun y' _ hy' ↦ by
      simp [W_id, pmfReal_def, hy'.symm]) (fun h ↦ False.elim (h (Finset.mem_univ y)))]
    simp [W_id, pmfReal_def]
  have hYU : publicYU pXY W_id = (jointSnd pXY).map fun y ↦ (y, y) := by
    refine pmf_ext_real fun ⟨y₁, y₂⟩ ↦ ?_
    rw [pmfReal_publicYU, pmfReal_def ((jointSnd pXY).map _), PMF.map_apply]
    rw [tsum_eq_single y₁ (fun y' hy' ↦ ite_eq_right fun h ↦ hy' (Prod.mk.inj h).1.symm)]
    by_cases h : y₁ = y₂
    · subst h
      simp [W_id, pmfReal_def]
    · simp [W_id, pmfReal_def, Ne.symm h]
  have hent_YU : entropy2 (publicYU pXY W_id) = entropy2 (jointSnd pXY) := by
    rw [hYU, entropy2_def, entropy2_def]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_eq_single y₁ (fun y₂ _ hy₂ ↦ by
      have h0 : pmfReal ((jointSnd pXY).map fun y ↦ (y, y)) (y₁, y₂) = 0 := by
        rw [pmfReal_map_fiber (fun y : Y ↦ (y, y)) (jointSnd pXY) ∅ (y₁, y₂)
          (fun y ↦ ⟨fun h ↦ False.elim (hy₂ ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)),
            fun h ↦ False.elim (Finset.notMem_empty y h)⟩), Finset.sum_empty]
      simp [h0]) (fun h ↦ False.elim (h (Finset.mem_univ y₁)))]
    have h1 : pmfReal ((jointSnd pXY).map fun y ↦ (y, y)) (y₁, y₁) =
        pmfReal (jointSnd pXY) y₁ := by
      rw [pmfReal_map_fiber (fun y : Y ↦ (y, y)) (jointSnd pXY) {y₁} (y₁, y₁)
        (fun y ↦ ⟨fun h ↦ Finset.mem_singleton.2 (Prod.mk.inj h).1,
          fun h ↦ by obtain rfl := Finset.mem_singleton.1 h; rfl⟩),
        Finset.sum_singleton]
    rw [h1]
  have hsnd_YU : jointSnd (publicYU pXY W_id) = jointSnd pXY := by
    refine pmf_ext_real fun y ↦ ?_
    rw [pmfReal_jointSnd]
    simp_rw [pmfReal_publicYU]
    rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by
      simp [W_id, pmfReal_def, Ne.symm hy']) (fun h ↦ False.elim (h (Finset.mem_univ y)))]
    simp [W_id, pmfReal_def]
  refine ⟨by rw [hXU], ?_⟩
  rw [mutualInfo2_def, jointFst_publicYU, hsnd_YU, hent_YU]
  ring

end Mechanisms

/-! ### Carathéodory Cardinality Reduction and Compactness Existence -/

section CaratheodoryAndExistence

variable {X Y U : Type*}

/-- Conditional entropy expansion of `fullXU pXY W` over atoms of `fullU pXY W`. -/
lemma condEntropy2_fullXU_eq [Fintype X] [Fintype U]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    condEntropy2 (fullXU pXY W) = ∑ u : U, if hu : fullU pXY W u ≠ 0 then
      pmfReal (fullU pXY W) u *
        entropy2 (condPMF (fullXU pXY W) u (by simpa [jointSnd_fullXU] using hu)) else 0 := by
  rw [condEntropy2_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : fullU pXY W u = 0
  · simp [hu]
  · have h' : jointSnd (fullXU pXY W) u ≠ 0 := by simpa [jointSnd_fullXU] using hu
    rw [dite_eq_left hu, dite_eq_left h', jointSnd_fullXU]

/-- Conditional entropy expansion of `fullYU pXY W` over atoms of `fullU pXY W`. -/
lemma condEntropy2_fullYU_eq [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    condEntropy2 (fullYU pXY W) = ∑ u : U, if hu : fullU pXY W u ≠ 0 then
      pmfReal (fullU pXY W) u *
        entropy2 (condPMF (fullYU pXY W) u (by simpa [jointSnd_fullYU] using hu)) else 0 := by
  rw [condEntropy2_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : fullU pXY W u = 0
  · simp [hu]
  · have h' : jointSnd (fullYU pXY W) u ≠ 0 := by simpa [jointSnd_fullYU] using hu
    rw [dite_eq_left hu, dite_eq_left h', jointSnd_fullYU]

private def fullJointCond [Fintype X] [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) (u : U) (hu : fullU pXY W u ≠ 0) : PMF (X × Y) :=
  condPMF (fullJoint pXY W) u (by simpa [jointSnd_def, fullU] using hu)

private lemma pmfReal_fullJointCond [Fintype X] [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) (u : U) (hu : fullU pXY W u ≠ 0) (x : X) (y : Y) :
    pmfReal (fullJointCond pXY W u hu) (x, y) =
      pmfReal pXY (x, y) * pmfReal (W (x, y)) u / pmfReal (fullU pXY W) u := by
  rw [fullJointCond, pmfReal_condPMF, pmfReal_fullJoint]
  congr 1

private lemma jointFst_fullJointCond [Fintype X] [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) (u : U) (hu : fullU pXY W u ≠ 0) :
    jointFst (fullJointCond pXY W u hu) =
      condPMF (fullXU pXY W) u (by simpa [jointSnd_fullXU] using hu) := by
  refine pmf_ext_real fun x ↦ ?_
  rw [pmfReal_jointFst, pmfReal_condPMF, pmfReal_fullXU, jointSnd_fullXU, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ ↦ pmfReal_fullJointCond pXY W u hu x y

private lemma jointSnd_fullJointCond [Fintype X] [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) (u : U) (hu : fullU pXY W u ≠ 0) :
    jointSnd (fullJointCond pXY W u hu) =
      condPMF (fullYU pXY W) u (by simpa [jointSnd_fullYU] using hu) := by
  refine pmf_ext_real fun y ↦ ?_
  rw [pmfReal_jointSnd, pmfReal_condPMF, pmfReal_fullYU, jointSnd_fullYU, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ pmfReal_fullJointCond pXY W u hu x y

private lemma condEntropy2_caratheodory_aux {X Y U ι A : Type*}
    [Fintype X] [Fintype Y] [Fintype U] [Fintype ι] [Fintype A]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) {N : ℕ}
    (u : ι → U) (hu_ne : ∀ i : ι, fullU pXY W (u i) ≠ 0)
    (w : ι → ℝ) (hw_pos : ∀ i : ι, 0 < w i)
    (e : ι → Fin N) (he : Function.Injective e)
    (q : PMF ((X × Y) × ι))
    (hq_real : ∀ xy i, pmfReal q (xy, i) = w i * pmfReal (fullJointCond pXY W (u i) (hu_ne i)) xy)
    (qN : PMF ((X × Y) × Fin N)) (hqN_eq : qN = q.map (Prod.map id e))
    (hqN_Snd : ∀ k : Fin N, pmfReal (jointSnd qN) k =
      if hk : ∃ i, e i = k then w hk.choose else 0)
    (π : X × Y → A) :
    condEntropy2 (qN.map fun t ↦ (π t.1, t.2)) =
      ∑ i : ι, w i * entropy2 ((fullJointCond pXY W (u i) (hu_ne i)).map π) := by
  classical
  let pA : PMF (A × Fin N) := qN.map fun t ↦ (π t.1, t.2)
  have hpA_snd : jointSnd pA = jointSnd qN := by
    rw [jointSnd_def, jointSnd_def, PMF.map_comp]; rfl
  rw [condEntropy2_eq_sum]
  have hsub : Finset.univ.image e ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub fun k _ hk_not ↦ by
    have hk0 : pmfReal (jointSnd pA) k = 0 := by
      rw [hpA_snd, hqN_Snd, dite_eq_right (by simpa using hk_not)]
    split_ifs with h
    · exact False.elim (h ((pmfReal_eq_zero_iff _ _).1 hk0))
    · rfl]
  rw [Finset.sum_image fun i₁ _ i₂ _ h ↦ he h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi_ne : jointSnd pA (e i) ≠ 0 := by
    rw [← pmfReal_pos_iff, hpA_snd, hqN_Snd, dite_eq_left ⟨i, rfl⟩]
    have hi_eq : (⟨i, rfl⟩ : ∃ j, e j = e i).choose = i :=
      he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
    rw [hi_eq]
    exact hw_pos i
  have hsnd_val : pmfReal (jointSnd pA) (e i) = w i := by
    rw [hpA_snd, hqN_Snd, dite_eq_left ⟨i, rfl⟩]
    congr 1
    exact he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
  rw [dite_eq_left hwi_ne, hsnd_val]
  congr 2
  refine pmf_ext_real fun a ↦ ?_
  rw [pmfReal_condPMF, hsnd_val]
  have hpA_map : pA = (q.map fun t ↦ (π t.1, t.2)).map (Prod.map id e) := by
    dsimp [pA]; rw [hqN_eq, PMF.map_comp, PMF.map_comp]; rfl
  have hpA_eval : pmfReal pA (a, e i) = pmfReal (q.map fun t ↦ (π t.1, t.2)) (a, i) := by
    rw [hpA_map, pmfReal_def]
    rw [PMF.map_apply]
    rw [tsum_eq_single (a, i) fun x hne ↦ by
      split_ifs with h
      · exact False.elim (hne (Prod.ext (Prod.mk.inj h).1.symm (he (Prod.mk.inj h).2.symm)))
      · rfl]
    simp [pmfReal_def]
  have hfib : pmfReal (q.map fun t ↦ (π t.1, t.2)) (a, i) =
      w i * pmfReal ((fullJointCond pXY W (u i) (hu_ne i)).map π) a := by
    rw [pmfReal_map_fiber (fun t : (X × Y) × ι ↦ (π t.1, t.2)) q
      ((Finset.univ.filter fun xy : X × Y ↦ π xy = a).map
        ⟨fun xy ↦ (xy, i), fun xy₁ xy₂ h ↦ (Prod.mk.inj h).1⟩) (a, i)
      (fun ⟨xy', i'⟩ ↦ by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨xy', (Prod.mk.inj h).1, (Prod.mk.inj h).2 ▸ rfl⟩,
          fun ⟨xy, h1, h2⟩ ↦ by cases h2; exact Prod.ext h1 rfl⟩),
      Finset.sum_map]
    rw [pmfReal_map_fiber π (fullJointCond pXY W (u i) (hu_ne i))
      (Finset.univ.filter fun xy ↦ π xy = a) a
      (fun xy ↦ ⟨fun h ↦ Finset.mem_filter.2 ⟨Finset.mem_univ xy, h⟩,
        fun h ↦ (Finset.mem_filter.1 h).2⟩),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    exact hq_real xy i
  rw [hpA_eval, hfib, mul_div_cancel_left₀ _ (hw_pos i).ne']

/-- **Carathéodory cardinality reduction (full observation)**: for any finite alphabet `U` and
mechanism `W : X × Y → PMF U`, there exists a mechanism on `Fin (Fintype.card (X × Y) + 3)`
achieving the exact same `I(X; U)` and `I(Y; U)`. -/
lemma exists_fullChannel_fin_card [Fintype X] [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    ∃ W' : X × Y → PMF (Fin (Fintype.card (X × Y) + 3)),
      mutualInfo2 (fullXU pXY W') = mutualInfo2 (fullXU pXY W) ∧
      mutualInfo2 (fullYU pXY W') = mutualInfo2 (fullYU pXY W) := by
  classical
  let N := Fintype.card (X × Y) + 3
  let E := (X × Y → ℝ) × ℝ × ℝ
  let supp : Finset U := Finset.univ.filter fun u ↦ fullU pXY W u ≠ 0
  let φ : { u : U // u ∈ supp } → E := fun ⟨u, hu⟩ ↦
    have hu' : fullU pXY W u ≠ 0 := (Finset.mem_filter.1 hu).2
    (fun z ↦ pmfReal (fullJointCond pXY W u hu') z,
      entropy2 (jointFst (fullJointCond pXY W u hu')),
      entropy2 (jointSnd (fullJointCond pXY W u hu')))
  let target : E :=
    (fun z ↦ pmfReal pXY z, condEntropy2 (fullXU pXY W), condEntropy2 (fullYU pXY W))
  have hsum_one : ∑ u : { u : U // u ∈ supp }, pmfReal (fullU pXY W) u.1 = 1 := by
    rw [Finset.sum_coe_sort supp (fun u ↦ pmfReal (fullU pXY W) u),
      ← sum_pmfReal_eq_one (fullU pXY W)]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      exact (pmfReal_eq_zero_iff _ _).2 hu
  have htarget_eq :
      ∑ u : { u : U // u ∈ supp }, pmfReal (fullU pXY W) u.1 • φ u = target := by
    have hsub : supp ⊆ Finset.univ := Finset.filter_subset _ _
    ext1
    · funext ⟨x, y⟩
      rw [Prod.fst_sum, Finset.sum_apply]
      have hsum_xy : ∑ u : U, pmfReal pXY (x, y) * pmfReal (W (x, y)) u = pmfReal pXY (x, y) := by
        rw [← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
      dsimp only [target]
      rw [← hsum_xy]
      symm
      rw [← Finset.sum_subset hsub (fun u _ hu ↦ by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
        have hu0 : pmfReal (fullU pXY W) u = 0 := (pmfReal_eq_zero_iff _ _).2 hu
        have hle : pmfReal pXY (x, y) * pmfReal (W (x, y)) u ≤
            ∑ x' : X, ∑ y' : Y, pmfReal pXY (x', y') * pmfReal (W (x', y')) u :=
          (Finset.single_le_sum (f := fun y' ↦ pmfReal pXY (x, y') * pmfReal (W (x, y')) u)
            (fun y' _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
            (Finset.mem_univ y)).trans
            (Finset.single_le_sum
              (f := fun x' ↦ ∑ y' : Y, pmfReal pXY (x', y') * pmfReal (W (x', y')) u)
              (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦
                mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _)) (Finset.mem_univ x))
        rw [← pmfReal_fullU, hu0] at hle
        exact le_antisymm hle (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _)))]
      rw [← Finset.sum_coe_sort supp]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rcases u with ⟨u, hu⟩
      have hu' : fullU pXY W u ≠ 0 := (Finset.mem_filter.1 hu).2
      change pmfReal pXY (x, y) * pmfReal (W (x, y)) u =
        pmfReal (fullU pXY W) u * pmfReal (fullJointCond pXY W u hu') (x, y)
      rw [pmfReal_fullJointCond, mul_div_cancel₀ _ ((pmfReal_pos_iff _ _).2 hu').ne']
    · ext
      · dsimp only [target]
        rw [Prod.snd_sum, Prod.fst_sum, condEntropy2_fullXU_eq]
        symm
        rw [← Finset.sum_subset hsub (fun u _ hu ↦ by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
          exact dite_eq_right fun h ↦ absurd hu h)]
        rw [← Finset.sum_coe_sort supp]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rcases u with ⟨u, hu⟩
        have hu' : fullU pXY W u ≠ 0 := (Finset.mem_filter.1 hu).2
        dsimp only [φ]
        rw [dite_eq_left hu', jointFst_fullJointCond]
        rfl
      · dsimp only [target]
        rw [Prod.snd_sum, Prod.snd_sum, condEntropy2_fullYU_eq]
        symm
        rw [← Finset.sum_subset hsub (fun u _ hu ↦ by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
          exact dite_eq_right fun h ↦ absurd hu h)]
        rw [← Finset.sum_coe_sort supp]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rcases u with ⟨u, hu⟩
        have hu' : fullU pXY W u ≠ 0 := (Finset.mem_filter.1 hu).2
        dsimp only [φ]
        rw [dite_eq_left hu', jointSnd_fullJointCond]
        rfl
  have hmem_hull : target ∈ convexHull ℝ (Set.range φ) := by
    rw [← htarget_eq]
    exact (convex_convexHull ℝ (Set.range φ)).sum_mem
      (fun u _ ↦ pmfReal_nonneg _ _) hsum_one
      fun u _ ↦ subset_convexHull ℝ (Set.range φ) ⟨u, rfl⟩
  obtain ⟨ι, _, z, w, hz_range, hz_aff, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem_hull
  have hfinrank : Module.finrank ℝ E = Fintype.card (X × Y) + 2 := by
    simp [E, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card ι ≤ N :=
    calc Fintype.card ι
        ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := hz_aff.card_le_finrank_succ
      _ ≤ Module.finrank ℝ E + 1 := Nat.succ_le_succ (Submodule.finrank_le _)
      _ = N := by rw [hfinrank]
  choose u hu_eq using fun i : ι ↦ hz_range ⟨i, rfl⟩
  have hu_ne : ∀ i : ι, fullU pXY W (u i).1 ≠ 0 := fun i ↦ (Finset.mem_filter.1 (u i).2).2
  have hq_sum : ∑ t : (X × Y) × ι,
      ENNReal.ofReal (w t.2 * pmfReal (fullJointCond pXY W (u t.2).1 (hu_ne t.2)) t.1) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ mul_nonneg (hw_pos t.2).le (pmfReal_nonneg _ _)]
    have hr : ∑ t : (X × Y) × ι,
        w t.2 * pmfReal (fullJointCond pXY W (u t.2).1 (hu_ne t.2)) t.1 = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hw_sum
      dsimp only
      rw [← Finset.mul_sum]
      convert mul_one (w i)
      convert sum_pmfReal_eq_one (fullJointCond pXY W (u i).1 (hu_ne i))
    rw [hr, ENNReal.ofReal_one]
  let q : PMF ((X × Y) × ι) := PMF.ofFintype
    (fun t : (X × Y) × ι ↦
      ENNReal.ofReal (w t.2 * pmfReal (fullJointCond pXY W (u t.2).1 (hu_ne t.2)) t.1))
    hq_sum
  have hq_real : ∀ xy i,
      pmfReal q (xy, i) = w i * pmfReal (fullJointCond pXY W (u i).1 (hu_ne i)) xy :=
    fun xy i ↦ by
      rw [pmfReal_def, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (mul_nonneg (hw_pos i).le (pmfReal_nonneg _ _))
  let e : ι → Fin N := Fin.castLE hcard ∘ Fintype.equivFin ι
  have he : Function.Injective e := (Fin.castLE_injective hcard).comp (Fintype.equivFin ι).injective
  let qN : PMF ((X × Y) × Fin N) := q.map (Prod.map id e)
  have hqN_fst : jointFst qN = pXY := by
    refine pmf_ext_real fun xy ↦ ?_
    have hfst : jointFst qN = jointFst q := by
      rw [jointFst_def, jointFst_def]; dsimp [qN]; rw [PMF.map_comp]; rfl
    rw [hfst, pmfReal_jointFst]
    have htarget1 := congrFun (congrArg Prod.fst hw_eq) xy
    dsimp only [target] at htarget1
    have htarget1' : ∑ i : ι, w i * (z i).1 xy = pmfReal pXY xy := by
      rw [← htarget1, Prod.fst_sum, Finset.sum_apply]; rfl
    rw [← htarget1']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hq_real, ← hu_eq i]
  let W' : X × Y → PMF (Fin N) := fun xy ↦
    if hxy : pXY xy ≠ 0 then
      (qN.fiberCond Prod.fst xy (by rw [← jointFst_def, hqN_fst]; exact hxy)).map Prod.snd
    else PMF.pure ⟨0, by omega⟩
  have hfullJoint : fullJoint pXY W' = qN := by
    refine pmf_ext_real fun ⟨xy, k⟩ ↦ ?_
    rw [pmfReal_fullJoint]
    by_cases hxy : pXY xy = 0
    · have hxy_r : pmfReal pXY xy = 0 := (pmfReal_eq_zero_iff pXY xy).2 hxy
      have hqN_r : pmfReal qN (xy, k) = 0 :=
        pmfReal_eq_zero_of_jointFst_eq_zero qN (hqN_fst ▸ hxy) k
      rw [hxy_r, zero_mul, hqN_r]
    · have hW' : pmfReal (W' xy) k = pmfReal qN (xy, k) / pmfReal pXY xy := by
        simp only [W', dite_eq_left hxy]
        rw [pmfReal_map_snd_fiberCond qN xy (hqN_fst ▸ hxy) k, hqN_fst]
      rw [hW', mul_div_cancel₀ _ ((pmfReal_pos_iff pXY xy).2 hxy).ne']
  have hqSnd : ∀ i : ι, pmfReal (jointSnd q) i = w i := fun i ↦ by
    rw [pmfReal_jointSnd]
    simp_rw [hq_real, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
  have hqN_Snd : ∀ k : Fin N, pmfReal (jointSnd qN) k =
      if hk : ∃ i, e i = k then w hk.choose else 0 := fun k ↦ by
    rw [pmfReal_jointSnd]
    have hmap : ∀ xy : X × Y, pmfReal qN (xy, k) =
        if hk : ∃ i, e i = k then pmfReal q (xy, hk.choose) else 0 := fun xy ↦ by
      dsimp [qN]
      rw [pmfReal_def]
      rw [PMF.map_apply]
      split_ifs with hk
      · obtain ⟨i, rfl⟩ := hk
        have hch : (⟨i, rfl⟩ : ∃ j, e j = e i).choose = i :=
          he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
        rw [hch, tsum_eq_single (xy, i) fun x hne ↦ by
          split_ifs with h
          · exact False.elim (hne (Prod.ext (Prod.mk.inj h).1.symm (he (Prod.mk.inj h).2.symm)))
          · rfl]
        simp [pmfReal_def]
      · rw [tsum_fintype]
        exact congr_arg ENNReal.toReal
          (Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hk ⟨x.2, (Prod.mk.inj h).2.symm⟩)
    simp_rw [hmap]
    split_ifs with hk
    · rw [← pmfReal_jointSnd q hk.choose, hqSnd]
    · simp
  refine ⟨W', ?_, ?_⟩
  · have hxu_eq : fullXU pXY W' = qN.map fun t ↦ (t.1.1, t.2) := by
      rw [fullXU, hfullJoint]
    rw [mutualInfo2_eq_entropy_sub_condEntropy, mutualInfo2_eq_entropy_sub_condEntropy,
      jointFst_fullXU, jointFst_fullXU, hxu_eq,
      condEntropy2_caratheodory_aux pXY W (fun i ↦ (u i).1) hu_ne w hw_pos e he q hq_real
        qN rfl hqN_Snd Prod.fst]
    congr 1
    have htarget2 := congrArg (fun e : E ↦ e.2.1) hw_eq
    dsimp only [target] at htarget2
    have htarget2' : ∑ i : ι, w i * (z i).2.1 = condEntropy2 (fullXU pXY W) := by
      rw [← htarget2, Prod.snd_sum, Prod.fst_sum]; rfl
    rw [← htarget2']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrArg (fun e : E ↦ e.2.1) (hu_eq i)
    dsimp [φ] at hi
    rw [← hi, jointFst_def]
  · have hyu_eq : fullYU pXY W' = qN.map fun t ↦ (t.1.2, t.2) := by
      rw [fullYU, hfullJoint]
    rw [mutualInfo2_eq_entropy_sub_condEntropy, mutualInfo2_eq_entropy_sub_condEntropy,
      jointFst_fullYU, jointFst_fullYU, hyu_eq,
      condEntropy2_caratheodory_aux pXY W (fun i ↦ (u i).1) hu_ne w hw_pos e he q hq_real
        qN rfl hqN_Snd Prod.snd]
    congr 1
    have htarget3 := congrArg (fun e : E ↦ e.2.2) hw_eq
    dsimp only [target] at htarget3
    have htarget3' : ∑ i : ι, w i * (z i).2.2 = condEntropy2 (fullYU pXY W) := by
      rw [← htarget3, Prod.snd_sum, Prod.snd_sum]; rfl
    rw [← htarget3']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrArg (fun e : E ↦ e.2.2) (hu_eq i)
    dsimp [φ] at hi
    rw [← hi, jointSnd_def]

/-- Conditional entropy expansion of `publicXU pXY W` over atoms of `publicU pXY W`. -/
lemma condEntropy2_publicXU_eq [Fintype X] [Fintype U]
    (pXY : PMF (X × Y)) (W : Y → PMF U) :
    condEntropy2 (publicXU pXY W) = ∑ u : U, if hu : publicU pXY W u ≠ 0 then
      pmfReal (publicU pXY W) u *
        entropy2 (condPMF (publicXU pXY W) u (by simpa [jointSnd_publicXU] using hu)) else 0 :=
  condEntropy2_fullXU_eq pXY (publicToFull W)

/-- Conditional entropy expansion of `publicYU pXY W` over atoms of `publicU pXY W`. -/
lemma condEntropy2_publicYU_eq [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : Y → PMF U) :
    condEntropy2 (publicYU pXY W) = ∑ u : U, if hu : publicU pXY W u ≠ 0 then
      pmfReal (publicU pXY W) u *
        entropy2 (condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu)) else 0 :=
  condEntropy2_fullYU_eq pXY (publicToFull W)

/-- **Carathéodory cardinality reduction (public observation)**: for any finite alphabet `U` and
public-data mechanism `W : Y → PMF U`, there exists a public-data mechanism on
`Fin (Fintype.card Y + 3)` achieving the exact same `I(X; U)` and `I(Y; U)`. -/
lemma exists_publicChannel_fin_card [Fintype X] [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : Y → PMF U) :
    ∃ W' : Y → PMF (Fin (Fintype.card Y + 3)),
      mutualInfo2 (publicXU pXY W') = mutualInfo2 (publicXU pXY W) ∧
      mutualInfo2 (publicYU pXY W') = mutualInfo2 (publicYU pXY W) := by
  classical
  let M := Fintype.card Y + 3
  let E := (Y → ℝ) × ℝ × ℝ
  let supp : Finset U := Finset.univ.filter fun u ↦ publicU pXY W u ≠ 0
  let qY : ∀ u : U, publicU pXY W u ≠ 0 → PMF Y := fun u hu ↦
    condPMF (publicYU pXY W) u (by simpa [jointSnd_publicYU] using hu)
  let qX : ∀ u : U, publicU pXY W u ≠ 0 → PMF X := fun u hu ↦
    condPMF (publicXU pXY W) u (by simpa [jointSnd_publicXU] using hu)
  have hqY_real : ∀ u hu y, pmfReal (qY u hu) y =
      pmfReal (jointSnd pXY) y * pmfReal (W y) u / pmfReal (publicU pXY W) u := fun u hu y ↦ by
    dsimp [qY]
    rw [pmfReal_condPMF, pmfReal_publicYU, jointSnd_publicYU]
  have hqX_eq : ∀ (q : PMF Y) (u : U) (hu : publicU pXY W u ≠ 0),
      (∀ y, pmfReal q y = pmfReal (qY u hu) y) →
      ∀ x, pmfReal (qX u hu) x = ∑ y : Y, pmfReal q y *
        (if hy : jointSnd pXY y ≠ 0 then pmfReal (condPMF pXY y hy) x else 0) := by
    intro q u hu hq x
    dsimp [qX]
    rw [pmfReal_condPMF, pmfReal_publicXU, jointSnd_publicXU, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hq y, hqY_real u hu y]
    by_cases hy : jointSnd pXY y = 0
    · have hyr : pmfReal (jointSnd pXY) y = 0 := (pmfReal_eq_zero_iff _ _).2 hy
      have hxy : pmfReal pXY (x, y) = 0 := pmfReal_eq_zero_of_jointSnd_eq_zero pXY hy x
      simp [hy, hyr, hxy]
    · have hyr : pmfReal (jointSnd pXY) y ≠ 0 := ((pmfReal_pos_iff _ _).2 hy).ne'
      rw [dite_eq_left hy, pmfReal_condPMF]
      field_simp
  let ψ : { u : U // u ∈ supp } → E := fun ⟨u, hu⟩ ↦
    have hu' : publicU pXY W u ≠ 0 := (Finset.mem_filter.1 hu).2
    (fun y ↦ pmfReal (qY u hu') y, entropy2 (qX u hu'), entropy2 (qY u hu'))
  let target : E :=
    (fun y ↦ pmfReal (jointSnd pXY) y, condEntropy2 (publicXU pXY W), condEntropy2 (publicYU pXY W))
  have hsum_one : ∑ u : { u : U // u ∈ supp }, pmfReal (publicU pXY W) u.1 = 1 := by
    rw [Finset.sum_coe_sort supp (fun u ↦ pmfReal (publicU pXY W) u),
      ← sum_pmfReal_eq_one (publicU pXY W)]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      exact (pmfReal_eq_zero_iff _ _).2 hu
  have htarget_eq :
      ∑ u : { u : U // u ∈ supp }, pmfReal (publicU pXY W) u.1 • ψ u = target := by
    have hsub : supp ⊆ Finset.univ := Finset.filter_subset _ _
    ext1
    · funext y
      rw [Prod.fst_sum, Finset.sum_apply]
      have hsum_y : ∑ u : U, pmfReal (jointSnd pXY) y * pmfReal (W y) u =
          pmfReal (jointSnd pXY) y := by
        rw [← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
      dsimp only [target]
      rw [← hsum_y]
      symm
      rw [← Finset.sum_subset hsub (fun u _ hu ↦ by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
        have hu0 : pmfReal (publicU pXY W) u = 0 := (pmfReal_eq_zero_iff _ _).2 hu
        have hle : pmfReal (jointSnd pXY) y * pmfReal (W y) u ≤
            ∑ y' : Y, pmfReal (jointSnd pXY) y' * pmfReal (W y') u :=
          Finset.single_le_sum (f := fun y' ↦ pmfReal (jointSnd pXY) y' * pmfReal (W y') u)
            (fun y' _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _)) (Finset.mem_univ y)
        rw [← pmfReal_publicU, hu0] at hle
        exact le_antisymm hle (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _)))]
      rw [← Finset.sum_coe_sort supp]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rcases u with ⟨u, hu⟩
      have hu' : publicU pXY W u ≠ 0 := (Finset.mem_filter.1 hu).2
      change pmfReal (jointSnd pXY) y * pmfReal (W y) u =
        pmfReal (publicU pXY W) u * pmfReal (qY u hu') y
      rw [hqY_real u hu' y, mul_div_cancel₀ _ ((pmfReal_pos_iff _ _).2 hu').ne']
    · ext
      · dsimp only [target]
        rw [Prod.snd_sum, Prod.fst_sum, condEntropy2_publicXU_eq]
        symm
        rw [← Finset.sum_subset hsub (fun u _ hu ↦ by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
          exact dite_eq_right fun h ↦ absurd hu h)]
        rw [← Finset.sum_coe_sort supp]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rcases u with ⟨u, hu⟩
        have hu' : publicU pXY W u ≠ 0 := (Finset.mem_filter.1 hu).2
        dsimp only [ψ]
        rw [dite_eq_left hu']
        rfl
      · dsimp only [target]
        rw [Prod.snd_sum, Prod.snd_sum, condEntropy2_publicYU_eq]
        symm
        rw [← Finset.sum_subset hsub (fun u _ hu ↦ by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
          exact dite_eq_right fun h ↦ absurd hu h)]
        rw [← Finset.sum_coe_sort supp]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rcases u with ⟨u, hu⟩
        have hu' : publicU pXY W u ≠ 0 := (Finset.mem_filter.1 hu).2
        dsimp only [ψ]
        rw [dite_eq_left hu']
        rfl
  have hmem_hull : target ∈ convexHull ℝ (Set.range ψ) := by
    rw [← htarget_eq]
    exact (convex_convexHull ℝ (Set.range ψ)).sum_mem
      (fun u _ ↦ pmfReal_nonneg _ _) hsum_one
      fun u _ ↦ subset_convexHull ℝ (Set.range ψ) ⟨u, rfl⟩
  obtain ⟨ι, _, z, w, hz_range, hz_aff, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem_hull
  have hfinrank : Module.finrank ℝ E = Fintype.card Y + 2 := by
    simp [E, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card ι ≤ M :=
    calc Fintype.card ι
        ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := hz_aff.card_le_finrank_succ
      _ ≤ Module.finrank ℝ E + 1 := Nat.succ_le_succ (Submodule.finrank_le _)
      _ = M := by rw [hfinrank]
  choose u hu_eq using fun i : ι ↦ hz_range ⟨i, rfl⟩
  have hu_ne : ∀ i : ι, publicU pXY W (u i).1 ≠ 0 := fun i ↦ (Finset.mem_filter.1 (u i).2).2
  have hq_sum : ∑ t : Y × ι,
      ENNReal.ofReal (w t.2 * pmfReal (qY (u t.2).1 (hu_ne t.2)) t.1) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ mul_nonneg (hw_pos t.2).le (pmfReal_nonneg _ _)]
    have hr : ∑ t : Y × ι, w t.2 * pmfReal (qY (u t.2).1 (hu_ne t.2)) t.1 = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hw_sum
      dsimp only
      rw [← Finset.mul_sum]
      convert mul_one (w i)
      convert sum_pmfReal_eq_one (qY (u i).1 (hu_ne i))
    rw [hr, ENNReal.ofReal_one]
  let q : PMF (Y × ι) := PMF.ofFintype
    (fun t : Y × ι ↦ ENNReal.ofReal (w t.2 * pmfReal (qY (u t.2).1 (hu_ne t.2)) t.1))
    hq_sum
  have hq_real : ∀ y i, pmfReal q (y, i) = w i * pmfReal (qY (u i).1 (hu_ne i)) y := fun y i ↦ by
    rw [pmfReal_def, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (mul_nonneg (hw_pos i).le (pmfReal_nonneg _ _))
  let e : ι → Fin M := Fin.castLE hcard ∘ Fintype.equivFin ι
  have he : Function.Injective e := (Fin.castLE_injective hcard).comp (Fintype.equivFin ι).injective
  let qM : PMF (Y × Fin M) := q.map (Prod.map id e)
  have hqM_fst : jointFst qM = jointSnd pXY := by
    refine pmf_ext_real fun y ↦ ?_
    have hfst : jointFst qM = jointFst q := by
      rw [jointFst_def, jointFst_def]; dsimp [qM]; rw [PMF.map_comp]; rfl
    rw [hfst, pmfReal_jointFst]
    have htarget1 := congrFun (congrArg Prod.fst hw_eq) y
    dsimp only [target] at htarget1
    have htarget1' : ∑ i : ι, w i * (z i).1 y = pmfReal (jointSnd pXY) y := by
      rw [← htarget1, Prod.fst_sum, Finset.sum_apply]; rfl
    rw [← htarget1']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hq_real, ← hu_eq i]
  let W' : Y → PMF (Fin M) := fun y ↦
    if hy : jointSnd pXY y ≠ 0 then
      (qM.fiberCond Prod.fst y (by rw [← jointFst_def, hqM_fst]; exact hy)).map Prod.snd
    else PMF.pure ⟨0, by omega⟩
  have hpublicYU : publicYU pXY W' = qM := by
    refine pmf_ext_real fun ⟨y, k⟩ ↦ ?_
    rw [pmfReal_publicYU]
    by_cases hy : jointSnd pXY y = 0
    · have hy_r : pmfReal (jointSnd pXY) y = 0 := (pmfReal_eq_zero_iff (jointSnd pXY) y).2 hy
      have hqM_r : pmfReal qM (y, k) = 0 :=
        pmfReal_eq_zero_of_jointFst_eq_zero qM (hqM_fst ▸ hy) k
      rw [hy_r, zero_mul, hqM_r]
    · have hW' : pmfReal (W' y) k = pmfReal qM (y, k) / pmfReal (jointSnd pXY) y := by
        simp only [W', dite_eq_left hy]
        rw [pmfReal_map_snd_fiberCond qM y (hqM_fst ▸ hy) k, hqM_fst]
      rw [hW', mul_div_cancel₀ _ ((pmfReal_pos_iff (jointSnd pXY) y).2 hy).ne']
  have hqSnd : ∀ i : ι, pmfReal (jointSnd q) i = w i := fun i ↦ by
    rw [pmfReal_jointSnd]
    simp_rw [hq_real, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
  have hqM_Snd : ∀ k : Fin M, pmfReal (jointSnd qM) k =
      if hk : ∃ i, e i = k then w hk.choose else 0 := fun k ↦ by
    rw [pmfReal_jointSnd]
    have hmap : ∀ y : Y, pmfReal qM (y, k) =
        if hk : ∃ i, e i = k then pmfReal q (y, hk.choose) else 0 := fun y ↦ by
      dsimp [qM]
      rw [pmfReal_def]
      rw [PMF.map_apply]
      split_ifs with hk
      · obtain ⟨i, rfl⟩ := hk
        have hch : (⟨i, rfl⟩ : ∃ j, e j = e i).choose = i :=
          he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
        rw [hch, tsum_eq_single (y, i) fun x hne ↦ by
          split_ifs with h
          · exact False.elim (hne (Prod.ext (Prod.mk.inj h).1.symm (he (Prod.mk.inj h).2.symm)))
          · rfl]
        simp [pmfReal_def]
      · rw [tsum_fintype]
        exact congr_arg ENNReal.toReal
          (Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hk ⟨x.2, (Prod.mk.inj h).2.symm⟩)
    simp_rw [hmap]
    split_ifs with hk
    · rw [← pmfReal_jointSnd q hk.choose, hqSnd]
    · simp
  have hU' : ∀ k : Fin M, pmfReal (publicU pXY W') k =
      if hk : ∃ i, e i = k then w hk.choose else 0 := fun k ↦ by
    have hsnd : publicU pXY W' = jointSnd (publicYU pXY W') := (jointSnd_publicYU pXY W').symm
    rw [hsnd, hpublicYU, hqM_Snd]
  have hcond_yu : ∀ i : ι, ∀ hi : publicU pXY W' (e i) ≠ 0,
      condPMF (publicYU pXY W') (e i) (by simpa [jointSnd_publicYU] using hi) =
        qY (u i).1 (hu_ne i) := fun i hi ↦ by
    refine pmf_ext_real fun y ↦ ?_
    rw [pmfReal_condPMF, jointSnd_publicYU, hU' (e i), dite_eq_left ⟨i, rfl⟩]
    have hi_eq : (⟨i, rfl⟩ : ∃ j, e j = e i).choose = i :=
      he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
    rw [hi_eq, hpublicYU]
    dsimp [qM]
    rw [pmfReal_def]
    rw [PMF.map_apply]
    rw [tsum_eq_single (y, i) fun x hne ↦ by
      split_ifs with h
      · exact False.elim (hne (Prod.ext (Prod.mk.inj h).1.symm (he (Prod.mk.inj h).2.symm)))
      · rfl]
    have hid : Prod.map id e (y, i) = (y, e i) := rfl
    rw [hid, ite_eq_left rfl, ← pmfReal_def, hq_real, mul_div_cancel_left₀ _ (hw_pos i).ne']
  have hcond_xu : ∀ i : ι, ∀ hi : publicU pXY W' (e i) ≠ 0,
      condPMF (publicXU pXY W') (e i) (by simpa [jointSnd_publicXU] using hi) =
        qX (u i).1 (hu_ne i) := fun i hi ↦ by
    refine pmf_ext_real fun x ↦ ?_
    rw [hqX_eq (condPMF (publicYU pXY W') (e i) (by simpa [jointSnd_publicYU] using hi))
      (u i).1 (hu_ne i) (fun y ↦ by rw [hcond_yu i hi])]
    rw [pmfReal_condPMF, jointSnd_publicXU, pmfReal_publicXU, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [pmfReal_condPMF, jointSnd_publicYU, pmfReal_publicYU]
    by_cases hy : jointSnd pXY y = 0
    · have hyr : pmfReal (jointSnd pXY) y = 0 := (pmfReal_eq_zero_iff _ _).2 hy
      have hxy : pmfReal pXY (x, y) = 0 := pmfReal_eq_zero_of_jointSnd_eq_zero pXY hy x
      simp [hy, hyr, hxy]
    · have hyr : pmfReal (jointSnd pXY) y ≠ 0 := ((pmfReal_pos_iff _ _).2 hy).ne'
      rw [dite_eq_left hy, pmfReal_condPMF]
      field_simp
  refine ⟨W', ?_, ?_⟩
  · rw [mutualInfo2_eq_entropy_sub_condEntropy, mutualInfo2_eq_entropy_sub_condEntropy,
      jointFst_publicXU, jointFst_publicXU, condEntropy2_publicXU_eq]
    congr 1
    have hsub : Finset.univ.image e ⊆ (Finset.univ : Finset (Fin M)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub fun k _ hk_not ↦ by
      have hk0 : pmfReal (publicU pXY W') k = 0 := by
        rw [hU', dite_eq_right (by simpa using hk_not)]
      split_ifs with h
      · exact False.elim (h ((pmfReal_eq_zero_iff _ _).1 hk0))
      · rfl]
    rw [Finset.sum_image fun i₁ _ i₂ _ h ↦ he h]
    have htarget2 := congrArg (fun e : E ↦ e.2.1) hw_eq
    dsimp only [target] at htarget2
    have htarget2' : ∑ i : ι, w i * (z i).2.1 = condEntropy2 (publicXU pXY W) := by
      rw [← htarget2, Prod.snd_sum, Prod.fst_sum]; rfl
    rw [← htarget2']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_ne : publicU pXY W' (e i) ≠ 0 := by
      rw [← pmfReal_pos_iff, hU' (e i), dite_eq_left ⟨i, rfl⟩]
      have hi_eq : (⟨i, rfl⟩ : ∃ j, e j = e i).choose = i :=
        he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
      rw [hi_eq]
      exact hw_pos i
    have hi_w : pmfReal (publicU pXY W') (e i) = w i := by
      rw [hU' (e i), dite_eq_left ⟨i, rfl⟩]
      congr 1
      exact he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
    rw [dite_eq_left hi_ne, hi_w, hcond_xu i hi_ne]
    congr 2
    exact congrArg (fun e : E ↦ e.2.1) (hu_eq i)
  · rw [mutualInfo2_eq_entropy_sub_condEntropy, mutualInfo2_eq_entropy_sub_condEntropy,
      jointFst_publicYU, jointFst_publicYU, condEntropy2_publicYU_eq]
    congr 1
    have hsub : Finset.univ.image e ⊆ (Finset.univ : Finset (Fin M)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub fun k _ hk_not ↦ by
      have hk0 : pmfReal (publicU pXY W') k = 0 := by
        rw [hU', dite_eq_right (by simpa using hk_not)]
      split_ifs with h
      · exact False.elim (h ((pmfReal_eq_zero_iff _ _).1 hk0))
      · rfl]
    rw [Finset.sum_image fun i₁ _ i₂ _ h ↦ he h]
    have htarget3 := congrArg (fun e : E ↦ e.2.2) hw_eq
    dsimp only [target] at htarget3
    have htarget3' : ∑ i : ι, w i * (z i).2.2 = condEntropy2 (publicYU pXY W) := by
      rw [← htarget3, Prod.snd_sum, Prod.snd_sum]; rfl
    rw [← htarget3']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_ne : publicU pXY W' (e i) ≠ 0 := by
      rw [← pmfReal_pos_iff, hU' (e i), dite_eq_left ⟨i, rfl⟩]
      have hi_eq : (⟨i, rfl⟩ : ∃ j, e j = e i).choose = i :=
        he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
      rw [hi_eq]
      exact hw_pos i
    have hi_w : pmfReal (publicU pXY W') (e i) = w i := by
      rw [hU' (e i), dite_eq_left ⟨i, rfl⟩]
      congr 1
      exact he (⟨i, rfl⟩ : ∃ j, e j = e i).choose_spec
    rw [dite_eq_left hi_ne, hi_w, hcond_yu i hi_ne]
    congr 2
    exact congrArg (fun e : E ↦ e.2.2) (hu_eq i)

end CaratheodoryAndExistence

end Papers.arxiv_2301_11754
