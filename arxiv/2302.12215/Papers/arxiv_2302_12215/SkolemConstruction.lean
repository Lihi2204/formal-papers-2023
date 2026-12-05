module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bursics, Péter Komjáth, "A coloring
   of the plane without monochromatic right triangles", arXiv:2302.12215 (v1),
   https://arxiv.org/abs/2302.12215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12215.SkolemDecomposition

/-!
# Transfinite Skolem-Closure Construction under CH

Countable Skolem-closure operator and transfinite $\omega_1$-recursion constructing a
`PlanarSkolemDecomposition` of `EuclideanSpace ℝ (Fin 2)` and `planarCurves` under the Continuum
Hypothesis (`Cardinal.ContinuumHypothesis`), following Balázs Bursics and Péter Komjáth,
`arXiv:2302.12215v1` (`main.tex`).

## Main declarations

* `Papers.arxiv_2302_12215.planarSkolemDecomposition`: constructs a continuous Skolem-closed
  $\omega_1$-decomposition $(H_\alpha, \mathcal{E}_\alpha)_{\alpha < \omega_1}$ satisfying
  conditions (1)--(5) under `Cardinal.ContinuumHypothesis`.

## Source correspondence

* Source paper: Balázs Bursics and Péter Komjáth, *A coloring of the plane without monochromatic
  right triangles*, `arXiv:2302.12215v1` (`main.tex`):
  - Skolem-closure existence of $(H_\alpha, \mathcal{E}_\alpha)_{\alpha < \omega_1}$ under CH
    (`main.tex:221-234`): `planarSkolemDecomposition`.

## Formalization notes

* The Skolem closure step for Condition (4) (`main.tex:229-230`) closes under antipodal points of
  $x \in H_\alpha \cap C$ to preserve countability of each stage; see
  `Papers/arxiv_2302_12215/README.md`.
-/

public section

namespace Papers.arxiv_2302_12215

open EuclideanGeometry Set
open scoped Cardinal Ordinal

/-! ### Countable Skolem-closure operator -/

section SkolemClosure

private noncomputable def skolemStepPts (S : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Set (Set (EuclideanSpace ℝ (Fin 2)))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  S ∪ {x | ∃ e₀ ∈ E, ∃ e₁ ∈ E, e₀ ≠ e₁ ∧ x ∈ e₀ ∩ e₁} ∪
    {y | ∃ C ∈ E, IsPlanarCircle C ∧ ∃ x ∈ S, x ∈ C ∧ y = antipodalPoint C x}

private noncomputable def skolemStepCrv (S : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Set (Set (EuclideanSpace ℝ (Fin 2)))) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  E ∪ {e | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ e = rulerLine x y} ∪
    {e | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ e = thalesCircle x y} ∪
    {e | ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        e = circumcircleOfTriple x y z} ∪
    {e | ∃ L ∈ E, IsPlanarLine L ∧ ∃ x ∈ S, x ∈ L ∧ e = perpLineThrough L x}

private noncomputable def skolemStep
    (p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  (skolemStepPts p.1 p.2, skolemStepCrv p.1 p.2)

private lemma subset_skolemStepPts (S : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Set (Set (EuclideanSpace ℝ (Fin 2)))) : S ⊆ skolemStepPts S E :=
  fun _ hx ↦ Or.inl (Or.inl hx)

private lemma subset_skolemStepCrv (S : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Set (Set (EuclideanSpace ℝ (Fin 2)))) : E ⊆ skolemStepCrv S E :=
  fun _ he ↦ Or.inl (Or.inl (Or.inl (Or.inl he)))

private lemma skolemStepCrv_subset_planarCurves {S : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Set (Set (EuclideanSpace ℝ (Fin 2)))} (hE : E ⊆ planarCurves) :
    skolemStepCrv S E ⊆ planarCurves := by
  intro e he
  rcases he with (((he | ⟨x, -, y, -, hxy, rfl⟩) | ⟨x, -, y, -, hxy, rfl⟩) |
      ⟨x, -, y, -, z, -, hnc, rfl⟩) | ⟨L, -, hL, x, -, -, rfl⟩
  · exact hE he
  · exact mem_planarCurves_iff.mpr (Or.inl (isPlanarLine_rulerLine hxy))
  · exact mem_planarCurves_iff.mpr (Or.inr (isPlanarCircle_thalesCircle hxy))
  · exact mem_planarCurves_iff.mpr (Or.inr (isPlanarCircle_circumcircleOfTriple hnc))
  · exact mem_planarCurves_iff.mpr (Or.inl (isPlanarLine_perpLineThrough hL x))

private lemma countable_skolemStepPts {S : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Set (Set (EuclideanSpace ℝ (Fin 2)))} (hS : S.Countable) (hE : E.Countable)
    (hE_sub : E ⊆ planarCurves) : (skolemStepPts S E).Countable := by
  classical
  refine (hS.union ?_).union ?_
  · have hsub : {x | ∃ e₀ ∈ E, ∃ e₁ ∈ E, e₀ ≠ e₁ ∧ x ∈ e₀ ∩ e₁} ⊆
        ⋃ e₀ ∈ E, ⋃ e₁ ∈ E, if e₀ = e₁ then ∅ else e₀ ∩ e₁ := by
      rintro x ⟨e₀, he₀, e₁, he₁, hne, hx⟩
      refine Set.mem_iUnion₂.mpr ⟨e₀, he₀, Set.mem_iUnion₂.mpr ⟨e₁, he₁, ?_⟩⟩
      simp [hne, hx]
    refine (hE.biUnion fun e₀ he₀ ↦ hE.biUnion fun e₁ he₁ ↦ ?_).mono hsub
    split_ifs with heq
    · exact Set.countable_empty
    · exact (finite_inter_of_mem_planarCurves_ne (hE_sub he₀) (hE_sub he₁) heq).countable
  · have hsub : {y | ∃ C ∈ E, IsPlanarCircle C ∧ ∃ x ∈ S, x ∈ C ∧ y = antipodalPoint C x} ⊆
        ⋃ C ∈ E, ⋃ x ∈ S, {antipodalPoint C x} := by
      rintro y ⟨C, hC, -, x, hxS, -, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨C, hC, Set.mem_iUnion₂.mpr ⟨x, hxS, Set.mem_singleton _⟩⟩
    exact (hE.biUnion fun C _ ↦ hS.biUnion fun x _ ↦
      Set.countable_singleton (antipodalPoint C x)).mono hsub

private lemma countable_skolemStepCrv {S : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Set (Set (EuclideanSpace ℝ (Fin 2)))} (hS : S.Countable) (hE : E.Countable) :
    (skolemStepCrv S E).Countable := by
  refine (((hE.union ?_).union ?_).union ?_).union ?_
  · refine (hS.biUnion fun x _ ↦ hS.biUnion fun y _ ↦ Set.countable_singleton (rulerLine x y)).mono
      ?_
    rintro e ⟨x, hx, y, hy, -, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion₂.mpr ⟨y, hy, Set.mem_singleton _⟩⟩
  · refine (hS.biUnion fun x _ ↦ hS.biUnion fun y _ ↦
        Set.countable_singleton (thalesCircle x y)).mono ?_
    rintro e ⟨x, hx, y, hy, -, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion₂.mpr ⟨y, hy, Set.mem_singleton _⟩⟩
  · refine (hS.biUnion fun x _ ↦ hS.biUnion fun y _ ↦ hS.biUnion fun z _ ↦
        Set.countable_singleton (circumcircleOfTriple x y z)).mono ?_
    rintro e ⟨x, hx, y, hy, z, hz, -, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion₂.mpr ⟨y, hy,
      Set.mem_iUnion₂.mpr ⟨z, hz, Set.mem_singleton _⟩⟩⟩
  · refine (hE.biUnion fun L _ ↦ hS.biUnion fun x _ ↦
        Set.countable_singleton (perpLineThrough L x)).mono ?_
    rintro e ⟨L, hL, -, x, hx, -, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨L, hL, Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_singleton _⟩⟩

private noncomputable def skolemIter :
    ℕ → Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2))) →
      Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))
  | 0, p => p
  | n + 1, p => skolemStep (skolemIter n p)

private lemma skolemIter_mono (p : Set (EuclideanSpace ℝ (Fin 2)) ×
    Set (Set (EuclideanSpace ℝ (Fin 2)))) {m n : ℕ} (h : m ≤ n) :
    (skolemIter m p).1 ⊆ (skolemIter n p).1 ∧ (skolemIter m p).2 ⊆ (skolemIter n p).2 := by
  induction h with
  | refl => exact ⟨Subset.rfl, Subset.rfl⟩
  | @step k _ ih =>
    exact ⟨ih.1.trans (subset_skolemStepPts _ _), ih.2.trans (subset_skolemStepCrv _ _)⟩

private lemma skolemIter_crv_subset_planarCurves
    {p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hp : p.2 ⊆ planarCurves) (n : ℕ) :
    (skolemIter n p).2 ⊆ planarCurves := by
  induction n with
  | zero => exact hp
  | succ k ih => exact skolemStepCrv_subset_planarCurves ih

private lemma countable_skolemIter
    {p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hp1 : p.1.Countable) (hp2 : p.2.Countable) (hp_sub : p.2 ⊆ planarCurves) (n : ℕ) :
    (skolemIter n p).1.Countable ∧ (skolemIter n p).2.Countable := by
  induction n with
  | zero => exact ⟨hp1, hp2⟩
  | succ k ih =>
    exact ⟨countable_skolemStepPts ih.1 ih.2 (skolemIter_crv_subset_planarCurves hp_sub k),
      countable_skolemStepCrv ih.1 ih.2⟩

private noncomputable def skolemClosure
    (p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  (⋃ n : ℕ, (skolemIter n p).1, ⋃ n : ℕ, (skolemIter n p).2)

private lemma subset_skolemClosure_fst
    (p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    p.1 ⊆ (skolemClosure p).1 :=
  Set.subset_iUnion (fun n : ℕ ↦ (skolemIter n p).1) 0

private lemma subset_skolemClosure_snd
    (p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    p.2 ⊆ (skolemClosure p).2 :=
  Set.subset_iUnion (fun n : ℕ ↦ (skolemIter n p).2) 0

private lemma skolemClosure_snd_subset_planarCurves
    {p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hp : p.2 ⊆ planarCurves) :
    (skolemClosure p).2 ⊆ planarCurves :=
  Set.iUnion_subset fun n ↦ skolemIter_crv_subset_planarCurves hp n

private lemma countable_skolemClosure
    {p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hp1 : p.1.Countable) (hp2 : p.2.Countable) (hp_sub : p.2 ⊆ planarCurves) :
    (skolemClosure p).1.Countable ∧ (skolemClosure p).2.Countable :=
  ⟨Set.countable_iUnion fun n ↦ (countable_skolemIter hp1 hp2 hp_sub n).1,
    Set.countable_iUnion fun n ↦ (countable_skolemIter hp1 hp2 hp_sub n).2⟩

private def IsSkolemClosedPair
    (p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  (∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ p.1 → y ∈ p.1 → x ≠ y → rulerLine x y ∈ p.2) ∧
  (∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ p.1 → y ∈ p.1 → x ≠ y → thalesCircle x y ∈ p.2) ∧
  (∀ {x y z : EuclideanSpace ℝ (Fin 2)}, x ∈ p.1 → y ∈ p.1 → z ∈ p.1 →
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) →
    circumcircleOfTriple x y z ∈ p.2) ∧
  (∀ {e₀ e₁ : Set (EuclideanSpace ℝ (Fin 2))}, e₀ ∈ p.2 → e₁ ∈ p.2 → e₀ ≠ e₁ →
    e₀ ∩ e₁ ⊆ p.1) ∧
  (∀ {C : Set (EuclideanSpace ℝ (Fin 2))}, IsPlanarCircle C → C ∈ p.2 →
    ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ p.1 → x ∈ C → antipodalPoint C x ∈ p.1) ∧
  (∀ {L : Set (EuclideanSpace ℝ (Fin 2))}, IsPlanarLine L → L ∈ p.2 →
    ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ p.1 → x ∈ L → perpLineThrough L x ∈ p.2)

private lemma isSkolemClosedPair_empty :
    IsSkolemClosedPair ((∅ : Set (EuclideanSpace ℝ (Fin 2))),
      (∅ : Set (Set (EuclideanSpace ℝ (Fin 2))))) := by
  refine ⟨fun {_ _} hx _ ↦ hx.elim, fun {_ _} hx _ ↦ hx.elim, fun {_ _ _} hx _ _ ↦ hx.elim,
    fun {_ _} he₀ _ _ ↦ he₀.elim, fun {_} _ hC {_} _ ↦ hC.elim, fun {_} _ hL {_} _ ↦ hL.elim⟩

private lemma exists_skolemIter_mem₂ {α β : Type*}
    {A : ℕ → Set α} {B : ℕ → Set β}
    (hA : ∀ {m n}, m ≤ n → A m ⊆ A n) (hB : ∀ {m n}, m ≤ n → B m ⊆ B n)
    {x : α} {y : β} (hx : x ∈ ⋃ n, A n) (hy : y ∈ ⋃ n, B n) :
    ∃ N : ℕ, x ∈ A N ∧ y ∈ B N := by
  obtain ⟨n₁, hx₁⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n₂, hy₂⟩ := Set.mem_iUnion.mp hy
  exact ⟨max n₁ n₂, hA (le_max_left n₁ n₂) hx₁, hB (le_max_right n₁ n₂) hy₂⟩

private lemma isSkolemClosedPair_skolemClosure
    (p : Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsSkolemClosedPair (skolemClosure p) := by
  have hm1 : ∀ {m n}, m ≤ n → (skolemIter m p).1 ⊆ (skolemIter n p).1 :=
    fun h ↦ (skolemIter_mono p h).1
  have hm2 : ∀ {m n}, m ≤ n → (skolemIter m p).2 ⊆ (skolemIter n p).2 :=
    fun h ↦ (skolemIter_mono p h).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    obtain ⟨N, hxN, hyN⟩ := exists_skolemIter_mem₂ hm1 hm1 hx hy
    exact Set.mem_iUnion.mpr ⟨N + 1, Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hxN, y, hyN, hxy, rfl⟩)))⟩
  · intro x y hx hy hxy
    obtain ⟨N, hxN, hyN⟩ := exists_skolemIter_mem₂ hm1 hm1 hx hy
    exact Set.mem_iUnion.mpr ⟨N + 1, Or.inl (Or.inl (Or.inr ⟨x, hxN, y, hyN, hxy, rfl⟩))⟩
  · intro x y z hx hy hz hnc
    obtain ⟨N₁, hx₁, hy₁⟩ := exists_skolemIter_mem₂ hm1 hm1 hx hy
    obtain ⟨n₃, hz₃⟩ := Set.mem_iUnion.mp hz
    let N := max N₁ n₃
    exact Set.mem_iUnion.mpr ⟨N + 1, Or.inl (Or.inr ⟨x, hm1 (le_max_left N₁ n₃) hx₁,
      y, hm1 (le_max_left N₁ n₃) hy₁, z, hm1 (le_max_right N₁ n₃) hz₃, hnc, rfl⟩)⟩
  · intro e₀ e₁ he₀ he₁ hne w hw
    obtain ⟨N, he₀N, he₁N⟩ := exists_skolemIter_mem₂ hm2 hm2 he₀ he₁
    exact Set.mem_iUnion.mpr ⟨N + 1, Or.inl (Or.inr ⟨e₀, he₀N, e₁, he₁N, hne, hw⟩)⟩
  · intro C hC hC_mem x hx_mem hxC
    obtain ⟨N, hCN, hxN⟩ := exists_skolemIter_mem₂ hm2 hm1 hC_mem hx_mem
    exact Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨C, hCN, hC, x, hxN, hxC, rfl⟩⟩
  · intro L hL hL_mem x hx_mem hxL
    obtain ⟨N, hLN, hxN⟩ := exists_skolemIter_mem₂ hm2 hm1 hL_mem hx_mem
    exact Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨L, hLN, hL, x, hxN, hxL, rfl⟩⟩

end SkolemClosure

/-! ### Transfinite Skolem-closure construction under CH -/

section TransfiniteConstruction

private lemma mk_toType_omega_one : #((ω₁ : Ordinal.{0}).ToType) = ℵ₁ := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

private lemma exists_omega_one_point_surj (hch : Cardinal.ContinuumHypothesis) :
    ∃ f : (ω₁ : Ordinal.{0}).ToType → EuclideanSpace ℝ (Fin 2), Function.Surjective f := by
  have hcard : #(EuclideanSpace ℝ (Fin 2)) ≤ #((ω₁ : Ordinal.{0}).ToType) := by
    rw [mk_euclideanSpace_fin_two, Cardinal.continuumHypothesis_iff.mp hch, mk_toType_omega_one]
  obtain ⟨g⟩ := hcard
  exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩

private lemma exists_omega_one_curve_surj (hch : Cardinal.ContinuumHypothesis) :
    ∃ f : (ω₁ : Ordinal.{0}).ToType → planarCurves, Function.Surjective f := by
  have : Nonempty planarCurves := planarCurves_nonempty.to_subtype
  have hcard : #planarCurves ≤ #((ω₁ : Ordinal.{0}).ToType) := by
    calc #planarCurves ≤ Cardinal.continuum.{0} := mk_planarCurves_le_continuum
      _ = ℵ₁ := Cardinal.continuumHypothesis_iff.mp hch
      _ = #((ω₁ : Ordinal.{0}).ToType) := mk_toType_omega_one.symm
  obtain ⟨g⟩ := hcard
  exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩

private noncomputable def skolemStage
    (seedPt : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2)))
    (seedCrv : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (α : Ordinal.{0}) :
    Set (EuclideanSpace ℝ (Fin 2)) × Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  Ordinal.limitRecOn α
    (∅, ∅)
    (fun β p ↦ skolemClosure (p.1 ∪ seedPt β, p.2 ∪ seedCrv β))
    (fun o _ ih ↦ (⋃ β : Set.Iio o, (ih β.1 β.2).1, ⋃ β : Set.Iio o, (ih β.1 β.2).2))

private lemma skolemStage_zero
    (seedPt : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2)))
    (seedCrv : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    skolemStage seedPt seedCrv 0 = (∅, ∅) :=
  Ordinal.limitRecOn_zero ..

private lemma skolemStage_add_one
    (seedPt : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2)))
    (seedCrv : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (α : Ordinal.{0}) :
    skolemStage seedPt seedCrv (α + 1) =
      skolemClosure ((skolemStage seedPt seedCrv α).1 ∪ seedPt α,
        (skolemStage seedPt seedCrv α).2 ∪ seedCrv α) :=
  Ordinal.limitRecOn_add_one ..

private lemma skolemStage_limit
    (seedPt : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2)))
    (seedCrv : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2))))
    {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) :
    skolemStage seedPt seedCrv o =
      (⋃ β : Set.Iio o, (skolemStage seedPt seedCrv β.1).1,
        ⋃ β : Set.Iio o, (skolemStage seedPt seedCrv β.1).2) :=
  Ordinal.limitRecOn_limit _ _ _ _ ho

private lemma skolemStage_mono
    (seedPt : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2)))
    (seedCrv : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2))))
    {α β : Ordinal.{0}} (h : α ≤ β) :
    (skolemStage seedPt seedCrv α).1 ⊆ (skolemStage seedPt seedCrv β).1 ∧
      (skolemStage seedPt seedCrv α).2 ⊆ (skolemStage seedPt seedCrv β).2 := by
  revert h
  refine Ordinal.limitRecOn β ?_ ?_ ?_
  · intro hα
    rw [nonpos_iff_eq_zero.mp hα]
    exact ⟨Subset.rfl, Subset.rfl⟩
  · intro γ ih hα
    rcases eq_or_lt_of_le hα with rfl | hlt
    · exact ⟨Subset.rfl, Subset.rfl⟩
    · obtain ⟨h1, h2⟩ := ih (Order.le_of_lt_add_one hlt)
      rw [skolemStage_add_one]
      let q := ((skolemStage seedPt seedCrv γ).1 ∪ seedPt γ,
        (skolemStage seedPt seedCrv γ).2 ∪ seedCrv γ)
      exact ⟨h1.trans (Set.subset_union_left.trans (subset_skolemClosure_fst q)),
        h2.trans (Set.subset_union_left.trans (subset_skolemClosure_snd q))⟩
  · intro o ho _ hα
    rcases eq_or_lt_of_le hα with rfl | hlt
    · exact ⟨Subset.rfl, Subset.rfl⟩
    · rw [skolemStage_limit seedPt seedCrv ho]
      exact ⟨Set.subset_iUnion (fun β : Set.Iio o ↦ (skolemStage seedPt seedCrv β.1).1) ⟨α, hlt⟩,
        Set.subset_iUnion (fun β : Set.Iio o ↦ (skolemStage seedPt seedCrv β.1).2) ⟨α, hlt⟩⟩

private lemma skolemStage_snd_subset_planarCurves
    (seedPt : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2)))
    {seedCrv : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hseed : ∀ α, seedCrv α ⊆ planarCurves) (α : Ordinal.{0}) :
    (skolemStage seedPt seedCrv α).2 ⊆ planarCurves := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [skolemStage_zero]
    exact Set.empty_subset _
  · intro β ih
    rw [skolemStage_add_one]
    exact skolemClosure_snd_subset_planarCurves (Set.union_subset ih (hseed β))
  · intro o ho ih
    rw [skolemStage_limit seedPt seedCrv ho]
    exact Set.iUnion_subset fun β ↦ ih β.1 β.2

private lemma skolemStage_countable
    {seedPt : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2))}
    {seedCrv : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hseedPt : ∀ α, (seedPt α).Countable)
    (hseedCrv : ∀ α, (seedCrv α).Countable)
    (hseedSub : ∀ α, seedCrv α ⊆ planarCurves)
    {α : Ordinal.{0}} (hα : α < ω₁) :
    (skolemStage seedPt seedCrv α).1.Countable ∧
      (skolemStage seedPt seedCrv α).2.Countable := by
  revert hα
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro _h0
    rw [skolemStage_zero]
    exact ⟨Set.countable_empty, Set.countable_empty⟩
  · intro β ih hβ1
    have hβ : β < ω₁ := (Order.lt_succ_iff.mpr le_rfl).trans
      (by simpa only [Order.succ_eq_add_one] using hβ1)
    obtain ⟨hc1, hc2⟩ := ih hβ
    rw [skolemStage_add_one]
    exact countable_skolemClosure (hc1.union (hseedPt β)) (hc2.union (hseedCrv β))
      (Set.union_subset (skolemStage_snd_subset_planarCurves seedPt hseedSub β) (hseedSub β))
  · intro o ho ih ho_lt
    have : Countable (Set.Iio o) := (Cardinal.countable_Iio_of_lt_omega_one ho_lt).to_subtype
    rw [skolemStage_limit seedPt seedCrv ho]
    exact ⟨Set.countable_iUnion fun β ↦ (ih β.1 β.2 (β.2.trans ho_lt)).1,
      Set.countable_iUnion fun β ↦ (ih β.1 β.2 (β.2.trans ho_lt)).2⟩

private lemma exists_skolemStage_lt_mem₂ {α β : Type*} {o : Ordinal.{0}}
    {A : Ordinal.{0} → Set α} {B : Ordinal.{0} → Set β}
    (hA : ∀ {γ₁ γ₂}, γ₁ ≤ γ₂ → A γ₁ ⊆ A γ₂) (hB : ∀ {γ₁ γ₂}, γ₁ ≤ γ₂ → B γ₁ ⊆ B γ₂)
    {x : α} {y : β} (hx : x ∈ ⋃ δ : Set.Iio o, A δ.1) (hy : y ∈ ⋃ δ : Set.Iio o, B δ.1) :
    ∃ γ < o, x ∈ A γ ∧ y ∈ B γ := by
  obtain ⟨β₁, hx₁⟩ := Set.mem_iUnion.mp hx
  obtain ⟨β₂, hy₂⟩ := Set.mem_iUnion.mp hy
  exact ⟨max β₁.1 β₂.1, max_lt β₁.2 β₂.2,
    hA (le_max_left β₁.1 β₂.1) hx₁, hB (le_max_right β₁.1 β₂.1) hy₂⟩

private lemma isSkolemClosedPair_skolemStage
    (seedPt : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2)))
    (seedCrv : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2))))
    (α : Ordinal.{0}) :
    IsSkolemClosedPair (skolemStage seedPt seedCrv α) := by
  have hm1 : ∀ {γ₁ γ₂}, γ₁ ≤ γ₂ →
      (skolemStage seedPt seedCrv γ₁).1 ⊆ (skolemStage seedPt seedCrv γ₂).1 :=
    fun h ↦ (skolemStage_mono seedPt seedCrv h).1
  have hm2 : ∀ {γ₁ γ₂}, γ₁ ≤ γ₂ →
      (skolemStage seedPt seedCrv γ₁).2 ⊆ (skolemStage seedPt seedCrv γ₂).2 :=
    fun h ↦ (skolemStage_mono seedPt seedCrv h).2
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [skolemStage_zero]
    exact isSkolemClosedPair_empty
  · intro β _ih
    rw [skolemStage_add_one]
    exact isSkolemClosedPair_skolemClosure _
  · intro o ho ih
    rw [skolemStage_limit seedPt seedCrv ho]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy hxy
      obtain ⟨γ, hγ, hxγ, hyγ⟩ := exists_skolemStage_lt_mem₂ hm1 hm1 hx hy
      exact Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, (ih γ hγ).1 hxγ hyγ hxy⟩
    · intro x y hx hy hxy
      obtain ⟨γ, hγ, hxγ, hyγ⟩ := exists_skolemStage_lt_mem₂ hm1 hm1 hx hy
      exact Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, (ih γ hγ).2.1 hxγ hyγ hxy⟩
    · intro x y z hx hy hz hnc
      obtain ⟨γ₁, hγ₁, hx₁, hy₁⟩ := exists_skolemStage_lt_mem₂ hm1 hm1 hx hy
      obtain ⟨β₃, hz₃⟩ := Set.mem_iUnion.mp hz
      let γ : Ordinal.{0} := max γ₁ β₃.1
      have hγ : γ < o := max_lt hγ₁ β₃.2
      exact Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, (ih γ hγ).2.2.1 (hm1 (le_max_left γ₁ β₃.1) hx₁)
        (hm1 (le_max_left γ₁ β₃.1) hy₁) (hm1 (le_max_right γ₁ β₃.1) hz₃) hnc⟩
    · intro e₀ e₁ he₀ he₁ hne w hw
      obtain ⟨γ, hγ, he₀γ, he₁γ⟩ := exists_skolemStage_lt_mem₂ hm2 hm2 he₀ he₁
      exact Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, (ih γ hγ).2.2.2.1 he₀γ he₁γ hne hw⟩
    · intro C hC hC_mem x hx_mem hxC
      obtain ⟨γ, hγ, hCγ, hxγ⟩ := exists_skolemStage_lt_mem₂ hm2 hm1 hC_mem hx_mem
      exact Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, (ih γ hγ).2.2.2.2.1 hC hCγ hxγ hxC⟩
    · intro L hL hL_mem x hx_mem hxL
      obtain ⟨γ, hγ, hLγ, hxγ⟩ := exists_skolemStage_lt_mem₂ hm2 hm1 hL_mem hx_mem
      exact Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, (ih γ hγ).2.2.2.2.2 hL hLγ hxγ hxL⟩

/-- Constructs a continuous Skolem-closed $\omega_1$-decomposition of the Euclidean plane and the
family `planarCurves` of planar lines and circles under `Cardinal.ContinuumHypothesis`. -/
noncomputable def planarSkolemDecomposition
    (hch : Cardinal.ContinuumHypothesis) : PlanarSkolemDecomposition := by
  let ptEnum : (ω₁ : Ordinal.{0}).ToType → EuclideanSpace ℝ (Fin 2) :=
    (exists_omega_one_point_surj hch).choose
  have hpt_surj : Function.Surjective ptEnum :=
    (exists_omega_one_point_surj hch).choose_spec
  let crvEnum : (ω₁ : Ordinal.{0}).ToType → planarCurves :=
    (exists_omega_one_curve_surj hch).choose
  have hcrv_surj : Function.Surjective crvEnum :=
    (exists_omega_one_curve_surj hch).choose_spec
  let seedPt : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2)) := fun α ↦
    @dite _ (α < ω₁) (Classical.propDecidable _)
      (fun hα ↦ {ptEnum (Ordinal.ToType.mk ⟨α, hα⟩)}) (fun _ ↦ ∅)
  let seedCrv : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2))) := fun α ↦
    @dite _ (α < ω₁) (Classical.propDecidable _)
      (fun hα ↦ {(crvEnum (Ordinal.ToType.mk ⟨α, hα⟩)).1}) (fun _ ↦ ∅)
  have hseedPt_cnt : ∀ α, (seedPt α).Countable := by
    intro α
    dsimp [seedPt]
    split_ifs
    · exact Set.countable_singleton _
    · exact Set.countable_empty
  have hseedCrv_cnt : ∀ α, (seedCrv α).Countable := by
    intro α
    dsimp [seedCrv]
    split_ifs
    · exact Set.countable_singleton _
    · exact Set.countable_empty
  have hseedCrv_sub : ∀ α, seedCrv α ⊆ planarCurves := by
    intro α
    dsimp [seedCrv]
    split_ifs with hα
    · exact Set.singleton_subset_iff.mpr (crvEnum (Ordinal.ToType.mk ⟨α, hα⟩)).2
    · exact Set.empty_subset _
  exact
    { points := fun α ↦ (skolemStage seedPt seedCrv α).1
      curves := fun α ↦ (skolemStage seedPt seedCrv α).2
      curves_subset := fun {α} _hα ↦ skolemStage_snd_subset_planarCurves seedPt hseedCrv_sub α
      points_zero := congrArg Prod.fst (skolemStage_zero seedPt seedCrv)
      curves_zero := congrArg Prod.snd (skolemStage_zero seedPt seedCrv)
      points_mono := fun {_ _} h ↦ (skolemStage_mono seedPt seedCrv h).1
      curves_mono := fun {_ _} h ↦ (skolemStage_mono seedPt seedCrv h).2
      points_limit := fun {_} _ho_lt ho ↦ congrArg Prod.fst (skolemStage_limit seedPt seedCrv ho)
      curves_limit := fun {_} _ho_lt ho ↦ congrArg Prod.snd (skolemStage_limit seedPt seedCrv ho)
      points_countable := fun {_} hα ↦
        (skolemStage_countable hseedPt_cnt hseedCrv_cnt hseedCrv_sub hα).1
      curves_countable := fun {_} hα ↦
        (skolemStage_countable hseedPt_cnt hseedCrv_cnt hseedCrv_sub hα).2
      points_exhaustive := fun x ↦ by
        obtain ⟨i, rfl⟩ := hpt_surj x
        let α : Ordinal.{0} := (Ordinal.ToType.mk.symm i).1
        have hα : α < ω₁ := (Ordinal.ToType.mk.symm i).2
        refine ⟨α + 1, add_one_lt_omega_one hα, ?_⟩
        have hmem_seed : ptEnum i ∈ seedPt α := by
          change ptEnum i ∈ @dite _ (α < ω₁) (Classical.propDecidable _)
            (fun h ↦ {ptEnum (Ordinal.ToType.mk ⟨α, h⟩)}) (fun _ ↦ ∅)
          rw [dite_eq_left hα]
          have hi : Ordinal.ToType.mk ⟨α, hα⟩ = i := Ordinal.ToType.mk.apply_symm_apply i
          rw [hi]
          exact Set.mem_singleton _
        rw [skolemStage_add_one]
        exact subset_skolemClosure_fst _ (Or.inr hmem_seed)
      curves_exhaustive := fun {e} he ↦ by
        obtain ⟨i, heq⟩ := hcrv_surj ⟨e, he⟩
        let α : Ordinal.{0} := (Ordinal.ToType.mk.symm i).1
        have hα : α < ω₁ := (Ordinal.ToType.mk.symm i).2
        refine ⟨α + 1, add_one_lt_omega_one hα, ?_⟩
        have hmem_seed : e ∈ seedCrv α := by
          change e ∈ @dite _ (α < ω₁) (Classical.propDecidable _)
            (fun h ↦ {(crvEnum (Ordinal.ToType.mk ⟨α, h⟩)).1}) (fun _ ↦ ∅)
          rw [dite_eq_left hα]
          have hi : Ordinal.ToType.mk ⟨α, hα⟩ = i := Ordinal.ToType.mk.apply_symm_apply i
          rw [hi, heq]
          exact Set.mem_singleton _
        rw [skolemStage_add_one]
        exact subset_skolemClosure_snd _ (Or.inr hmem_seed)
      rulerLine_mem_curves := fun {α} _hα {_ _} hx hy hxy ↦
        (isSkolemClosedPair_skolemStage seedPt seedCrv α).1 hx hy hxy
      thalesCircle_mem_curves := fun {α} _hα {_ _} hx hy hxy ↦
        (isSkolemClosedPair_skolemStage seedPt seedCrv α).2.1 hx hy hxy
      circumcircle_mem_curves := fun {α} _hα {_ _ _} hx hy hz hnc ↦
        (isSkolemClosedPair_skolemStage seedPt seedCrv α).2.2.1 hx hy hz hnc
      inter_subset_points := fun {α} _hα {_ _} he₀ he₁ hne ↦
        (isSkolemClosedPair_skolemStage seedPt seedCrv α).2.2.2.1 he₀ he₁ hne
      antipodal_mem_points := fun {α} _hα {_} hC hC_mem {_} hx hxC ↦
        (isSkolemClosedPair_skolemStage seedPt seedCrv α).2.2.2.2.1 hC hC_mem hx hxC
      perpLine_mem_curves := fun {α} _hα {_} hL hL_mem {_} hx hxL ↦
        (isSkolemClosedPair_skolemStage seedPt seedCrv α).2.2.2.2.2 hL hL_mem hx hxL }

end TransfiniteConstruction

end Papers.arxiv_2302_12215
