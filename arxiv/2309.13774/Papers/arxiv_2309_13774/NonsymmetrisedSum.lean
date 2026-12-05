module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v1),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.CoS2
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.GroupTheory.Perm.SumCongr
import Mathlib.Tactic.Ring

/-!
# Hyperoctahedral Action and Prefix Ordering for Nonsymmetrised CoS-2

Foundational symmetry and walk-ordering layer for Section II.E (`Nonsymmetrised sum`,
`main.tex:124-137`) and `Fig_FLOP_orderedV.pdf`:
- Action of `Hyperoctahedral n` (`B_n`, order `2^n * n!`) on `Fin (2 * n)` preserving
  `canonicalPairing n`, conjugating connected permutations, and freeness of
  `Hyperoctahedral (n - 1)` (`stabZero_free_on_connected`, `baseStabZero_free_on_connected`).
- Prefix ordering predicates (`PrefixOrderedEnds`, `PrefixOrderedVerts`), generalized cycle
  decomposition (`buildCyclesWith`, `cos2WalkCycles`), conjugation compatibility
  (`cos2WalkCycles_conj_map`), and lockstep prefix rigidity (`lockstep_prefix`).
- See `GuardedCoS2`, `OrderedEnds`, and `OrderedAll` for the guarded CoS-2 DAGs, complexity
  bounds, orbit bijections, and the `main.tex:128` counterexample.

## Source correspondence

- `main.tex` (Section II.E, lines 124-137)
- `Fig_FLOP_orderedV.pdf`

## Formalization Notes

None (see `OrderedAll` for `main.tex:128`).
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Part 0: Hyperoctahedral Group `B_n` via `TauCeti.WreathProduct` -/

/-- The hyperoctahedral group `B_n = Sym(Bool) ≀ Sym(Fin n)`. -/
abbrev Hyperoctahedral (n : ℕ) := TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)

namespace Hyperoctahedral

instance instFintype (n : ℕ) : Fintype (Hyperoctahedral n) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Faithful imprimitive permutation representation of `B_n` on `Fin n × Bool`. -/
def imprimitiveHom (n : ℕ) : Hyperoctahedral n →* Equiv.Perm (Fin n × Bool) :=
  TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin n) Bool

theorem imprimitiveHom_apply {n : ℕ} (b : Hyperoctahedral n) (i : Fin n) (c : Bool) :
    imprimitiveHom n b (i, c) = (b.right i, b.left (b.right i) c) := by
  exact TauCeti.WreathProduct.imprimitiveToPerm_apply (Equiv.Perm Bool) (Fin n) Bool b (i, c)

theorem imprimitiveHom_injective (n : ℕ) : Function.Injective (imprimitiveHom n) :=
  TauCeti.WreathProduct.imprimitiveToPerm_injective (Equiv.Perm Bool) (Fin n) Bool

theorem mem_range_imprimitiveHom_iff {n : ℕ} {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ (imprimitiveHom n).range ↔
      ∀ (i : Fin n) (c : Bool), (π (i, c)).1 = (π (i, !c)).1 := by
  rw [imprimitiveHom, TauCeti.WreathProduct.mem_range_imprimitiveToPerm_bool_iff]
  refine ⟨fun h i c ↦ (congrArg Prod.fst (h (i, c))).symm, fun h x ↦ ?_⟩
  have h1 : (π (x.1, !x.2)).1 = (π x).1 := (h x.1 x.2).symm
  have hne : π (x.1, !x.2) ≠ π x := π.injective.ne (fun heq ↦ by
    have := congrArg Prod.snd heq; simp at this)
  have h2 : (π (x.1, !x.2)).2 = !(π x).2 := by
    have h2ne : (π (x.1, !x.2)).2 ≠ (π x).2 := fun heq ↦ hne (Prod.ext h1 heq)
    revert h2ne; cases (π (x.1, !x.2)).2 <;> cases (π x).2 <;> decide
  exact Prod.ext h1 h2

theorem natCard_eq (n : ℕ) : Nat.card (Hyperoctahedral n) = 2 ^ n * n.factorial := by
  rw [Hyperoctahedral, TauCeti.WreathProduct.card, Nat.card_fin]
  have h2 : Nat.card (Equiv.Perm Bool) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [h2]

theorem card_eq (n : ℕ) : Fintype.card (Hyperoctahedral n) = 2 ^ n * n.factorial := by
  rw [← Nat.card_eq_fintype_card, natCard_eq]

/-- Inclusion of the base sign-flip subgroup `(Fin n → Equiv.Perm Bool)` into `B_n`. -/
def inclBase (n : ℕ) : (Fin n → Equiv.Perm Bool) →* Hyperoctahedral n :=
  SemidirectProduct.inl

@[simp] theorem left_inclBase {n : ℕ} (f : Fin n → Equiv.Perm Bool) :
    (inclBase n f).left = f := by
  simp [inclBase]

@[simp] theorem right_inclBase {n : ℕ} (f : Fin n → Equiv.Perm Bool) :
    (inclBase n f).right = 1 := by
  simp [inclBase]

theorem inclBase_injective (n : ℕ) : Function.Injective (inclBase n) :=
  SemidirectProduct.inl_injective

theorem inclBase_inj {n : ℕ} {f g : Fin n → Equiv.Perm Bool} :
    inclBase n f = inclBase n g ↔ f = g :=
  (inclBase_injective n).eq_iff

/-- Single-coordinate sign flip on index `i`. -/
def signFlip {n : ℕ} (i : Fin n) : Hyperoctahedral n :=
  inclBase n (Pi.mulSingle i (Equiv.swap false true))

theorem signFlip_def {n : ℕ} (i : Fin n) :
    signFlip i = inclBase n (Pi.mulSingle i (Equiv.swap false true)) := by
  rfl

theorem right_signFlip {n : ℕ} (i : Fin n) : (signFlip i).right = 1 := by
  simp [signFlip]

theorem left_signFlip_self {n : ℕ} (i : Fin n) :
    (signFlip i).left i = Equiv.swap false true := by
  simp [signFlip]

theorem left_signFlip_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    (signFlip i).left j = 1 := by
  simp [signFlip, h]

/-- Relabeling isomorphism `B_m ≃* B_n` induced by `m = n`. -/
def castEquiv {m n : ℕ} (h : m = n) : Hyperoctahedral m ≃* Hyperoctahedral n :=
  TauCeti.WreathProduct.congr (finCongr h)

theorem castEquiv_right {m n : ℕ} (h : m = n) (b : Hyperoctahedral m) :
    (castEquiv h b).right = (finCongr h).permCongr b.right :=
  TauCeti.WreathProduct.congr_right (finCongr h) b

theorem castEquiv_left {m n : ℕ} (h : m = n) (b : Hyperoctahedral m) (i : Fin n) :
    (castEquiv h b).left i = b.left (Fin.cast h.symm i) :=
  TauCeti.WreathProduct.congr_left (finCongr h) b i

/-- Block-diagonal embedding `B_m × B_n →* B_{m + n}`. -/
def blockHom (m n : ℕ) : Hyperoctahedral m × Hyperoctahedral n →* Hyperoctahedral (m + n) where
  toFun p := ⟨Fin.append p.1.left p.2.left, Equiv.Perm.finSumPerm p.1.right p.2.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
    · exact Equiv.Perm.finSumPerm_one
  map_mul' p q := by
    apply SemidirectProduct.ext
    · funext k
      rw [TauCeti.PermutationWreathProduct.mul_left]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [Equiv.Perm.smul_def, Equiv.Perm.finSumPerm_inv]
      · simp [Equiv.Perm.smul_def, Equiv.Perm.finSumPerm_inv]
    · exact (Equiv.Perm.finSumPerm_mul p.1.right q.1.right p.2.right q.2.right).symm

theorem right_blockHom {m n : ℕ} (a : Hyperoctahedral m) (b : Hyperoctahedral n) :
    (blockHom m n (a, b)).right = Equiv.Perm.finSumPerm a.right b.right := by
  rfl

theorem left_blockHom_castAdd {m n : ℕ} (a : Hyperoctahedral m) (b : Hyperoctahedral n)
    (i : Fin m) : (blockHom m n (a, b)).left (Fin.castAdd n i) = a.left i :=
  Fin.append_left a.left b.left i

theorem left_blockHom_natAdd {m n : ℕ} (a : Hyperoctahedral m) (b : Hyperoctahedral n)
    (j : Fin n) : (blockHom m n (a, b)).left (Fin.natAdd m j) = b.left j :=
  Fin.append_right a.left b.left j

theorem blockHom_injective (m n : ℕ) : Function.Injective (blockHom m n) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hL := congrArg SemidirectProduct.left h
  have hR := congrArg SemidirectProduct.right h
  refine Prod.ext (SemidirectProduct.ext (funext fun i ↦ ?_) (Equiv.ext fun i ↦ ?_))
    (SemidirectProduct.ext (funext fun j ↦ ?_) (Equiv.ext fun j ↦ ?_))
  · simpa [left_blockHom_castAdd] using congrFun hL (Fin.castAdd n i)
  · have := Equiv.congr_fun hR (Fin.castAdd n i)
    simp only [right_blockHom, Equiv.Perm.finSumPerm_apply_castAdd] at this
    exact Fin.castAdd_injective m n this
  · simpa [left_blockHom_natAdd] using congrFun hL (Fin.natAdd m j)
  · have := Equiv.congr_fun hR (Fin.natAdd m j)
    simp only [right_blockHom, Equiv.Perm.finSumPerm_apply_natAdd] at this
    exact Fin.natAdd_injective n m this

end Hyperoctahedral

/-! ### Part 1: Hyperoctahedral Group `B_n` Action on Diagram Vertices -/

/-- Canonical equivalence `Fin n × Bool ≃ Fin (2 * n)` sending `(i, false) ↦ i` and
`(i, true) ↦ i + n`, matching `canonicalPairing n`. -/
def vertexProdEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun p := ⟨if p.2 then p.1.val + n else p.1.val, by cases p.2 <;> simp <;> omega⟩
  invFun x := if hx : x.val < n then (⟨x.val, hx⟩, false) else (⟨x.val - n, by omega⟩, true)
  left_inv p := by
    rcases p with ⟨i, b⟩; cases b
    · simp [i.isLt]
    · have h : ¬ i.val + n < n := by omega
      dsimp only; simp [h]
  right_inv x := by by_cases hx : x.val < n <;> [ (ext; simp [hx]); (ext; simp [hx]; omega) ]

@[simp] theorem vertexProdEquiv_false {n : ℕ} (i : Fin n) :
    vertexProdEquiv n (i, false) = ⟨i.val, by omega⟩ := by dsimp [vertexProdEquiv]
@[simp] theorem vertexProdEquiv_true {n : ℕ} (i : Fin n) :
    vertexProdEquiv n (i, true) = ⟨i.val + n, by omega⟩ := by dsimp [vertexProdEquiv]
@[simp] theorem vertexProdEquiv_symm_lt {n : ℕ} {x : Fin (2 * n)} (hx : x.val < n) :
    (vertexProdEquiv n).symm x = (⟨x.val, hx⟩, false) := by dsimp [vertexProdEquiv]; simp [hx]
@[simp] theorem vertexProdEquiv_symm_ge {n : ℕ} {x : Fin (2 * n)} (hx : n ≤ x.val) :
    (vertexProdEquiv n).symm x = (⟨x.val - n, by omega⟩, true) := by
  dsimp [vertexProdEquiv]; simp [Nat.not_lt.mpr hx]

theorem vertexProdEquiv_not {n : ℕ} (i : Fin n) (c : Bool) :
    vertexProdEquiv n (i, !c) = (canonicalPairing n).bar (vertexProdEquiv n (i, c)) := by
  cases c <;> ext
  · simp [canonicalPairing_bar_lt ⟨i.val, by omega⟩ i.isLt]
  · simpa using (canonicalPairing_bar_ge ⟨i.val + n, by omega⟩ (Nat.le_add_left n i.val)).symm

/-- Faithful action of `Hyperoctahedral n` on `Fin (2 * n)` via `imprimitiveHom n`. -/
def hyperoctahedralVertAction (n : ℕ) : Hyperoctahedral n →* Equiv.Perm (Fin (2 * n)) :=
  ((vertexProdEquiv n).permCongrHom).toMonoidHom.comp (Hyperoctahedral.imprimitiveHom n)

theorem hyperoctahedralVertAction_def (n : ℕ) :
    hyperoctahedralVertAction n =
      ((vertexProdEquiv n).permCongrHom).toMonoidHom.comp (Hyperoctahedral.imprimitiveHom n) := by
  rfl

@[simp]
theorem hyperoctahedralVertAction_apply {n : ℕ} (b : Hyperoctahedral n) (i : Fin n) (c : Bool) :
    hyperoctahedralVertAction n b (vertexProdEquiv n (i, c)) =
      vertexProdEquiv n (b.right i, b.left (b.right i) c) := by
  change (vertexProdEquiv n).permCongr (Hyperoctahedral.imprimitiveHom n b)
      (vertexProdEquiv n (i, c)) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Hyperoctahedral.imprimitiveHom_apply]

theorem hyperoctahedralVertAction_injective (n : ℕ) :
    Function.Injective (hyperoctahedralVertAction n) :=
  ((vertexProdEquiv n).permCongrHom.injective).comp (Hyperoctahedral.imprimitiveHom_injective n)

theorem hyperoctahedralVertAction_natCard_range (n : ℕ) :
    Nat.card (hyperoctahedralVertAction n).range = 2 ^ n * n.factorial := by
  rw [← Hyperoctahedral.natCard_eq n]
  exact Nat.card_congr
    (MonoidHom.ofInjective (hyperoctahedralVertAction_injective n)).toEquiv.symm

private lemma perm_bool_not (e : Equiv.Perm Bool) (c : Bool) : e (!c) = !(e c) := by
  revert e c; decide

/-- Every element of `Hyperoctahedral n` commutes with `(canonicalPairing n).bar`. -/
theorem hyperoctahedralVertAction_bar (n : ℕ) (b : Hyperoctahedral n) (x : Fin (2 * n)) :
    hyperoctahedralVertAction n b ((canonicalPairing n).bar x) =
      (canonicalPairing n).bar (hyperoctahedralVertAction n b x) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (vertexProdEquiv n).surjective x
  rw [← vertexProdEquiv_not, hyperoctahedralVertAction_apply, hyperoctahedralVertAction_apply,
    ← vertexProdEquiv_not, perm_bool_not]

/-- `π ∈ (hyperoctahedralVertAction n).range` iff `π` commutes with `(canonicalPairing n).bar`. -/
theorem mem_range_hyperoctahedralVertAction_iff (n : ℕ) (π : Equiv.Perm (Fin (2 * n))) :
    π ∈ (hyperoctahedralVertAction n).range ↔
      ∀ x : Fin (2 * n), π ((canonicalPairing n).bar x) = (canonicalPairing n).bar (π x) := by
  refine ⟨fun ⟨b, hb⟩ x ↦ hb ▸ hyperoctahedralVertAction_bar n b x, fun hbar ↦ ?_⟩
  let π₀ : Equiv.Perm (Fin n × Bool) := (vertexProdEquiv n).symm.permCongr π
  have hfib : ∀ (i : Fin n) (c : Bool), (π₀ (i, c)).1 = (π₀ (i, !c)).1 := fun i c ↦ by
    have hv : vertexProdEquiv n (π₀ (i, !c)) =
        vertexProdEquiv n ((π₀ (i, c)).1, !(π₀ (i, c)).2) := by
      have h1 : vertexProdEquiv n (π₀ (i, !c)) = π (vertexProdEquiv n (i, !c)) := by
        simp [π₀, Equiv.permCongr_apply]
      have h2 : vertexProdEquiv n ((π₀ (i, c)).1, !(π₀ (i, c)).2) =
          (canonicalPairing n).bar (π (vertexProdEquiv n (i, c))) := by
        rw [vertexProdEquiv_not]; congr 1; simp [π₀, Equiv.permCongr_apply]
      rw [h1, h2, vertexProdEquiv_not, hbar]
    exact (congrArg Prod.fst ((vertexProdEquiv n).injective hv)).symm
  obtain ⟨b, hb⟩ := Hyperoctahedral.mem_range_imprimitiveHom_iff.mpr hfib
  refine ⟨b, ?_⟩
  change (vertexProdEquiv n).permCongr (Hyperoctahedral.imprimitiveHom n b) = π
  rw [hb]; ext x; simp [π₀, Equiv.permCongr_apply]

/-- Single-coordinate sign flip `Hyperoctahedral.signFlip i` swaps `i` and `i + n`. -/
theorem hyperoctahedralVertAction_signFlip {n : ℕ} (i : Fin n) :
    hyperoctahedralVertAction n (Hyperoctahedral.signFlip i) =
      Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + n, by omega⟩ := by
  ext x; obtain ⟨⟨j, c⟩, rfl⟩ := (vertexProdEquiv n).surjective x
  rw [hyperoctahedralVertAction_apply, Hyperoctahedral.right_signFlip, Equiv.Perm.one_apply]
  by_cases hj : j = i
  · subst hj; rw [Hyperoctahedral.left_signFlip_self]; cases c <;> simp
  · rw [Hyperoctahedral.left_signFlip_of_ne hj]
    have h1 : vertexProdEquiv n (j, c) ≠ ⟨i.val, by omega⟩ := fun h ↦
      hj (Fin.ext (by have hv := congrArg Fin.val h; cases c <;> simp at hv <;> omega))
    have h2 : vertexProdEquiv n (j, c) ≠ ⟨i.val + n, by omega⟩ := fun h ↦
      hj (Fin.ext (by have hv := congrArg Fin.val h; cases c <;> simp at hv <;> omega))
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Conjugation action of `Hyperoctahedral n` on `Equiv.Perm (Fin (2 * n))`. -/
def hyperoctahedralConj {n : ℕ} (b : Hyperoctahedral n) (σ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm (Fin (2 * n)) :=
  hyperoctahedralVertAction n b * σ * (hyperoctahedralVertAction n b)⁻¹

@[simp] theorem hyperoctahedralConj_one {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    hyperoctahedralConj (1 : Hyperoctahedral n) σ = σ := by simp [hyperoctahedralConj]

@[simp] theorem hyperoctahedralConj_mul {n : ℕ} (b₁ b₂ : Hyperoctahedral n)
    (σ : Equiv.Perm (Fin (2 * n))) :
    hyperoctahedralConj (b₁ * b₂) σ = hyperoctahedralConj b₁ (hyperoctahedralConj b₂ σ) := by
  simp only [hyperoctahedralConj, map_mul, mul_inv_rev]; group

theorem hyperoctahedralConj_apply {n : ℕ} (b : Hyperoctahedral n) (σ : Equiv.Perm (Fin (2 * n)))
    (x : Fin (2 * n)) :
    hyperoctahedralConj b σ (hyperoctahedralVertAction n b x) =
      hyperoctahedralVertAction n b (σ x) := by simp [hyperoctahedralConj]

private theorem permPairRel_conj_mp {n : ℕ} {P : Pairing n} {π σ : Equiv.Perm (Fin (2 * n))}
    (hbar : ∀ x, π (P.bar x) = P.bar (π x)) {a b : Fin (2 * n)} (hab : permPairRel P σ a b) :
    permPairRel P (π * σ * π⁻¹) (π a) (π b) := by
  rw [permPairRel_def] at hab ⊢
  induction hab with
  | rel u _ huv =>
    rcases huv with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl (by simp))
    · exact Relation.EqvGen.rel _ _ (Or.inr (hbar u))
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2

theorem permPairRel_conj {n : ℕ} {P : Pairing n} {π σ : Equiv.Perm (Fin (2 * n))}
    (hbar : ∀ x, π (P.bar x) = P.bar (π x)) (x y : Fin (2 * n)) :
    permPairRel P (π * σ * π⁻¹) (π x) (π y) ↔ permPairRel P σ x y := by
  refine ⟨fun h ↦ ?_, permPairRel_conj_mp hbar⟩
  have hi : ∀ z, π⁻¹ (P.bar z) = P.bar (π⁻¹ z) := fun z ↦ π.injective (by simp [hbar])
  simpa [mul_assoc] using permPairRel_conj_mp hi h

theorem isConnectedPerm_conj {n : ℕ} {P : Pairing n} {π σ : Equiv.Perm (Fin (2 * n))}
    (hbar : ∀ x, π (P.bar x) = P.bar (π x)) :
    IsConnectedPerm P (π * σ * π⁻¹) ↔ IsConnectedPerm P σ := by
  rw [isConnectedPerm_def, isConnectedPerm_def]
  exact ⟨fun h x y ↦ (permPairRel_conj hbar x y).mp (h (π x) (π y)),
    fun h x y ↦ by simpa using (permPairRel_conj hbar (π⁻¹ x) (π⁻¹ y)).mpr (h (π⁻¹ x) (π⁻¹ y))⟩

theorem isConnectedPerm_hyperoctahedralConj {n : ℕ} (b : Hyperoctahedral n)
    (σ : Equiv.Perm (Fin (2 * n))) :
    IsConnectedPerm (canonicalPairing n) (hyperoctahedralConj b σ) ↔
      IsConnectedPerm (canonicalPairing n) σ :=
  isConnectedPerm_conj (hyperoctahedralVertAction_bar n b)

private lemma flatten_map_map {α β : Type*} (f : α → β) :
    ∀ cs : List (List α), (cs.map (List.map f)).flatten = cs.flatten.map f
  | [] => rfl
  | _ :: cs => by
      simp only [List.map_cons, List.flatten_cons, List.map_append, flatten_map_map f cs]

private lemma isCyclePartition_map {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    {cs : List (List (Fin (2 * n)))} (hp : IsCyclePartition n cs) :
    IsCyclePartition n (cs.map (List.map π)) := by
  rw [isCyclePartition_def] at hp ⊢
  refine ⟨fun c hc ↦ ?_, by rw [flatten_map_map]; exact hp.2.1.map π.injective,
    by rw [flatten_map_map, List.length_map, hp.2.2]⟩
  rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩; simpa using hp.1 d hd

private lemma cycleListPerm_map_of_partition {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    {cs : List (List (Fin (2 * n)))} (hp : IsCyclePartition n cs) :
    cycleListPerm (cs.map (List.map π)) = π * cycleListPerm cs * π⁻¹ := by
  have hp' := isCyclePartition_map π hp; rw [isCyclePartition_def] at hp hp'; ext y
  have hmem : π⁻¹ y ∈ cs.flatten := List.mem_toFinset.mp
    ((isCyclePartition_univ ((isCyclePartition_def n _).mpr hp)) ▸ Finset.mem_univ _)
  obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hmem
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hxc
  have hnext := cycleListPerm_next (cs.map (List.map π)) hp'.2.1
    (List.mem_map.mpr ⟨c, hc, rfl⟩) i (by simp [hi])
  have hnext0 := cycleListPerm_next cs hp.2.1 hc i hi
  rw [show (c.map π)[i]'(by simp [hi]) = y by simp [hget]] at hnext; rw [hnext]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, List.getElem_map, List.length_map]
  exact congrArg Fin.val (congrArg π (by rw [← hget]; exact hnext0.symm))

theorem permNumCycles_conj {n : ℕ} (π σ : Equiv.Perm (Fin (2 * n))) :
    permNumCycles (π * σ * π⁻¹) = permNumCycles σ := by
  have hp := permCycles_isCyclePartition σ
  have hmap := cycleListPerm_map_of_partition π hp
  rw [cycleListPerm_permCycles] at hmap
  have hlen := cyclePartition_length_eq_permNumCycles (isCyclePartition_map π hp)
  rw [hmap, List.length_map] at hlen; exact hlen.symm.trans (permNumCycles_def σ).symm

theorem permNumCycles_hyperoctahedralConj {n : ℕ} (b : Hyperoctahedral n)
    (σ : Equiv.Perm (Fin (2 * n))) :
    permNumCycles (hyperoctahedralConj b σ) = permNumCycles σ := permNumCycles_conj _ σ

theorem sign_hyperoctahedralConj {n : ℕ} (b : Hyperoctahedral n) (σ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm.sign (hyperoctahedralConj b σ) = Equiv.Perm.sign σ := by
  dsimp only [hyperoctahedralConj]
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

theorem permWeight_conj {n : ℕ} {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (π σ : Equiv.Perm (Fin (2 * n))) (hg : ∀ x y, g (π x) (π y) = g x y) :
    permWeight g (π * σ * π⁻¹) = permWeight g σ := by
  rw [permWeight_def, permWeight_def, ← Equiv.prod_comp π (fun x ↦ g x ((π * σ * π⁻¹) x))]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  have hin : π⁻¹ (π y) = y := Equiv.symm_apply_apply π y
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hin]; exact hg y (σ y)

theorem permWeight_hyperoctahedralConj {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (b : Hyperoctahedral n)
    (σ : Equiv.Perm (Fin (2 * n)))
    (hg : ∀ x y, g (hyperoctahedralVertAction n b x) (hyperoctahedralVertAction n b y) = g x y) :
    permWeight g (hyperoctahedralConj b σ) = permWeight g σ := by
  dsimp only [hyperoctahedralConj]; exact permWeight_conj g _ σ hg

/-- Embedding of `Hyperoctahedral (n - 1)` as the vertex-0 stabilizer subgroup inside
`Hyperoctahedral n`, fixing both `0` and `n`. -/
def stabZeroHom (n : ℕ) : Hyperoctahedral (n - 1) →* Hyperoctahedral n :=
  if hn : 0 < n then
    (Hyperoctahedral.castEquiv (by omega : 1 + (n - 1) = n)).toMonoidHom.comp
      ((Hyperoctahedral.blockHom 1 (n - 1)).comp
        { toFun := fun b ↦ (1, b), map_one' := rfl, map_mul' := fun _ _ ↦ by simp })
  else 1

theorem stabZeroHom_injective (n : ℕ) : Function.Injective (stabZeroHom n) := by
  dsimp only [stabZeroHom]; split_ifs with hn
  · exact ((Hyperoctahedral.castEquiv (by omega : 1 + (n - 1) = n)).injective).comp
      ((Hyperoctahedral.blockHom_injective 1 (n - 1)).comp fun _ _ h ↦ congrArg Prod.snd h)
  · have hn0 : n = 0 := by omega
    subst hn0; have : Subsingleton (Hyperoctahedral (0 - 1)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Hyperoctahedral.card_eq]; simp)
    intro x y _; exact Subsingleton.elim x y

theorem stabZeroHom_right_zero {n : ℕ} (hn : 0 < n) (b : Hyperoctahedral (n - 1)) :
    (stabZeroHom n b).right ⟨0, hn⟩ = ⟨0, hn⟩ := by
  dsimp only [stabZeroHom]; split_ifs
  have hc : (finCongr (by omega : 1 + (n - 1) = n)).symm ⟨0, hn⟩ = Fin.castAdd (n - 1) 0 := by
    ext; simp
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.coe_mk,
    OneHom.coe_mk, Hyperoctahedral.castEquiv_right, Hyperoctahedral.right_blockHom,
    Equiv.permCongr_apply, hc, Equiv.Perm.finSumPerm_apply_castAdd]; ext; simp

theorem stabZeroHom_left_zero {n : ℕ} (hn : 0 < n) (b : Hyperoctahedral (n - 1)) :
    (stabZeroHom n b).left ⟨0, hn⟩ = 1 := by
  dsimp only [stabZeroHom]; split_ifs
  have hc : Fin.cast (by omega : 1 + (n - 1) = n).symm ⟨0, hn⟩ = Fin.castAdd (n - 1) 0 := by
    ext; simp
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.coe_mk,
    OneHom.coe_mk, Hyperoctahedral.castEquiv_left, hc, Hyperoctahedral.left_blockHom_castAdd]; rfl

theorem stabZeroHom_right_succ {n : ℕ} (hn : 0 < n) (b : Hyperoctahedral (n - 1))
    (j : Fin (n - 1)) :
    (stabZeroHom n b).right ⟨j.val + 1, by omega⟩ = ⟨(b.right j).val + 1, by omega⟩ := by
  dsimp only [stabZeroHom]; split_ifs
  have hc : (finCongr (by omega : 1 + (n - 1) = n)).symm ⟨j.val + 1, by omega⟩ =
      Fin.natAdd 1 j := by ext; simp; omega
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.coe_mk,
    OneHom.coe_mk, Hyperoctahedral.castEquiv_right, Hyperoctahedral.right_blockHom,
    Equiv.permCongr_apply, hc, Equiv.Perm.finSumPerm_apply_natAdd]; ext; simp; omega

theorem stabZeroHom_left_succ {n : ℕ} (hn : 0 < n) (b : Hyperoctahedral (n - 1))
    (j : Fin (n - 1)) : (stabZeroHom n b).left ⟨j.val + 1, by omega⟩ = b.left j := by
  dsimp only [stabZeroHom]; split_ifs
  have hc : Fin.cast (by omega : 1 + (n - 1) = n).symm ⟨j.val + 1, by omega⟩ =
      Fin.natAdd 1 j := by ext; simp; omega
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.coe_mk,
    OneHom.coe_mk, Hyperoctahedral.castEquiv_left, hc, Hyperoctahedral.left_blockHom_natAdd]

@[simp] theorem hyperoctahedralVertAction_stabZeroHom_zero {n : ℕ} (hn : 0 < n)
    (b : Hyperoctahedral (n - 1)) :
    hyperoctahedralVertAction n (stabZeroHom n b) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [show (⟨0, by omega⟩ : Fin (2 * n)) = vertexProdEquiv n (⟨0, hn⟩, false) from rfl,
    hyperoctahedralVertAction_apply, stabZeroHom_right_zero hn, stabZeroHom_left_zero hn]; rfl

@[simp] theorem hyperoctahedralVertAction_stabZeroHom_n {n : ℕ} (hn : 0 < n)
    (b : Hyperoctahedral (n - 1)) :
    hyperoctahedralVertAction n (stabZeroHom n b) ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
  rw [show (⟨n, by omega⟩ : Fin (2 * n)) = vertexProdEquiv n (⟨0, hn⟩, true) from by ext; simp,
    hyperoctahedralVertAction_apply, stabZeroHom_right_zero hn, stabZeroHom_left_zero hn]; rfl

/-- **Freeness of the vertex-0 stabilizer**: `Hyperoctahedral (n - 1)` acts freely by
conjugation on connected permutations of `Fin (2 * n)` under `canonicalPairing n`. -/
theorem stabZero_free_on_connected {n : ℕ} (b : Hyperoctahedral (n - 1))
    (σ : Equiv.Perm (Fin (2 * n))) (hconn : IsConnectedPerm (canonicalPairing n) σ)
    (hfix : hyperoctahedralConj (stabZeroHom n b) σ = σ) : b = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Hyperoctahedral (0 - 1)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Hyperoctahedral.card_eq]; simp)
    exact Subsingleton.elim b 1
  · let π := hyperoctahedralVertAction n (stabZeroHom n b)
    have hcomm : ∀ x, π (σ x) = σ (π x) := fun x ↦ by
      have h := congrArg (fun f : Equiv.Perm (Fin (2 * n)) ↦ f (π x)) hfix
      simpa [hyperoctahedralConj, π] using h
    have hbar := hyperoctahedralVertAction_bar n (stabZeroHom n b)
    have hpres : ∀ x y, permPairRel (canonicalPairing n) σ x y → (π x = x ↔ π y = y) := by
      intro x y hxy; rw [permPairRel_def] at hxy
      induction hxy with
      | rel u _ huv =>
        rcases huv with rfl | rfl
        · exact ⟨fun hu ↦ by rw [hcomm u, hu], fun hv ↦ σ.injective (by rw [← hcomm u, hv])⟩
        · exact ⟨fun hu ↦ by rw [hbar u, hu],
            fun hv ↦ (canonicalPairing n).bar_injective (by rw [← hbar u, hv])⟩
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
    have hπ1 : π = 1 := Equiv.ext fun x ↦ by
      rw [isConnectedPerm_def] at hconn
      exact (hpres ⟨0, by omega⟩ x (hconn ⟨0, by omega⟩ x)).mp
        (hyperoctahedralVertAction_stabZeroHom_zero hn b)
    exact stabZeroHom_injective n ((hyperoctahedralVertAction_injective n
      (hπ1.trans (map_one (hyperoctahedralVertAction n)).symm)).trans
      (map_one (stabZeroHom n)).symm)

/-- Inclusion of `(ℤ/2)^(n-1)` (base sign flips on pairs `1..n-1`) into `Hyperoctahedral n`. -/
def baseStabZeroHom (n : ℕ) : (Fin (n - 1) → Equiv.Perm Bool) →* Hyperoctahedral n :=
  (stabZeroHom n).comp (Hyperoctahedral.inclBase (n - 1))
theorem baseStabZeroHom_def (n : ℕ) :
    baseStabZeroHom n = (stabZeroHom n).comp (Hyperoctahedral.inclBase (n - 1)) := by rfl
theorem baseStabZeroHom_injective (n : ℕ) : Function.Injective (baseStabZeroHom n) :=
  (stabZeroHom_injective n).comp (Hyperoctahedral.inclBase_injective (n - 1))
theorem baseStabZero_free_on_connected {n : ℕ} (f : Fin (n - 1) → Equiv.Perm Bool)
    (σ : Equiv.Perm (Fin (2 * n))) (hconn : IsConnectedPerm (canonicalPairing n) σ)
    (hfix : hyperoctahedralConj (baseStabZeroHom n f) σ = σ) : f = 1 :=
  Hyperoctahedral.inclBase_injective (n - 1) ((stabZero_free_on_connected _ σ hconn hfix).trans
    (map_one (Hyperoctahedral.inclBase (n - 1))).symm)

@[simp] theorem hyperoctahedralVertAction_baseStabZeroHom_zero {n : ℕ} (hn : 0 < n)
    (f : Fin (n - 1) → Equiv.Perm Bool) :
    hyperoctahedralVertAction n (baseStabZeroHom n f) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [baseStabZeroHom_def]; exact hyperoctahedralVertAction_stabZeroHom_zero hn _

@[simp] theorem hyperoctahedralVertAction_baseStabZeroHom_n {n : ℕ} (hn : 0 < n)
    (f : Fin (n - 1) → Equiv.Perm Bool) :
    hyperoctahedralVertAction n (baseStabZeroHom n f) ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
  rw [baseStabZeroHom_def]; exact hyperoctahedralVertAction_stabZeroHom_n hn _

private lemma perm_bool_mul_self (e : Equiv.Perm Bool) : e * e = 1 := by revert e; decide

theorem hyperoctahedralVertAction_baseStabZeroHom_succ {n : ℕ} (hn : 0 < n)
    (f : Fin (n - 1) → Equiv.Perm Bool) (j : Fin (n - 1)) (c : Bool) :
    hyperoctahedralVertAction n (baseStabZeroHom n f)
      (vertexProdEquiv n (⟨j.val + 1, by omega⟩, c)) =
      vertexProdEquiv n (⟨j.val + 1, by omega⟩, f j c) := by
  have h := hyperoctahedralVertAction_apply (baseStabZeroHom n f) ⟨j.val + 1, by omega⟩ c
  dsimp only [baseStabZeroHom, MonoidHom.coe_comp, Function.comp_apply] at h ⊢
  rw [stabZeroHom_right_succ hn, stabZeroHom_left_succ hn] at h; simpa using h

theorem hyperoctahedralVertAction_baseStabZeroHom_inv {n : ℕ} (f : Fin (n - 1) → Equiv.Perm Bool) :
    (hyperoctahedralVertAction n (baseStabZeroHom n f))⁻¹ =
      hyperoctahedralVertAction n (baseStabZeroHom n f) := by
  rw [← map_inv, ← map_inv]; congr 2
  exact inv_eq_iff_mul_eq_one.mpr (funext fun j ↦ perm_bool_mul_self (f j))

theorem hyperoctahedralVertAction_baseStabZeroHom_dichotomy {n : ℕ}
    (f : Fin (n - 1) → Equiv.Perm Bool) (x : Fin (2 * n)) :
    hyperoctahedralVertAction n (baseStabZeroHom n f) x = x ∨
      hyperoctahedralVertAction n (baseStabZeroHom n f) x = (canonicalPairing n).bar x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact Fin.elim0 x
  obtain ⟨⟨i, c⟩, rfl⟩ := (vertexProdEquiv n).surjective x
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · rw [show i = ⟨0, hn⟩ from Fin.ext hi0]; left
    cases c <;> simp [baseStabZeroHom, hn]
  · let j : Fin (n - 1) := ⟨i.val - 1, by omega⟩
    rw [show i = ⟨j.val + 1, by omega⟩ from Fin.ext (by simp [j]; omega),
      hyperoctahedralVertAction_baseStabZeroHom_succ hn f j c, ← vertexProdEquiv_not]
    by_cases hf : f j c = c
    · left; rw [hf]
    · right; congr 2; revert hf; cases f j c <;> cases c <;> decide

/-! ### Shared Prefix Ordering, Cycle Decomposition, Guarded DAGs, and Orbit Equivalences -/

/-- Prefix predicate requiring every upper-half vertex `i + n` to appear after `i`. -/
def PrefixOrderedEnds (n : ℕ) (l : List (Fin (2 * n))) : Prop :=
  ∀ j (hj : j < l.length), n ≤ l[j].val → ⟨l[j].val - n, by omega⟩ ∈ l.take j

theorem prefixOrderedEnds_iff (n : ℕ) (l : List (Fin (2 * n))) :
    PrefixOrderedEnds n l ↔
      ∀ j (hj : j < l.length), n ≤ l[j].val → ⟨l[j].val - n, by omega⟩ ∈ l.take j := by rfl

/-- Prefix predicate requiring lower-half vertices `0, 1, ..., n - 1` to appear in order. -/
def PrefixOrderedVerts (n : ℕ) (l : List (Fin (2 * n))) : Prop :=
  ∀ j (hj : j < l.length), l[j].val < n →
    l[j].val = 0 ∨ ⟨l[j].val - 1, by omega⟩ ∈ l.take j

theorem prefixOrderedVerts_iff (n : ℕ) (l : List (Fin (2 * n))) :
    PrefixOrderedVerts n l ↔
      ∀ j (hj : j < l.length), l[j].val < n →
        l[j].val = 0 ∨ ⟨l[j].val - 1, by omega⟩ ∈ l.take j := by rfl

/-- Fin-indexed characterization of `PrefixOrderedEnds`. -/
theorem prefixOrderedEnds_iff_fin (n : ℕ) (l : List (Fin (2 * n))) :
    PrefixOrderedEnds n l ↔
      ∀ j : Fin l.length, n ≤ l[j.val].val → ⟨l[j.val].val - n, by omega⟩ ∈ l.take j.val := by
  rw [prefixOrderedEnds_iff]
  exact ⟨fun h j hge ↦ h j.val j.isLt hge, fun h j hj hge ↦ h ⟨j, hj⟩ hge⟩

/-- Computable `Decidable` instance for `PrefixOrderedEnds`. -/
instance instDecidablePrefixOrderedEnds (n : ℕ) (l : List (Fin (2 * n))) :
    Decidable (PrefixOrderedEnds n l) :=
  decidable_of_iff
    (∀ j : Fin l.length, n ≤ l[j.val].val → ⟨l[j.val].val - n, by omega⟩ ∈ l.take j.val)
    (prefixOrderedEnds_iff_fin n l).symm

/-- Fin-indexed characterization of `PrefixOrderedVerts`. -/
theorem prefixOrderedVerts_iff_fin (n : ℕ) (l : List (Fin (2 * n))) :
    PrefixOrderedVerts n l ↔
      ∀ j : Fin l.length, l[j.val].val < n →
        l[j.val].val = 0 ∨ ⟨l[j.val].val - 1, by omega⟩ ∈ l.take j.val := by
  rw [prefixOrderedVerts_iff]
  exact ⟨fun h j hlt ↦ h j.val j.isLt hlt, fun h j hj hlt ↦ h ⟨j, hj⟩ hlt⟩

/-- Computable `Decidable` instance for `PrefixOrderedVerts`. -/
instance instDecidablePrefixOrderedVerts (n : ℕ) (l : List (Fin (2 * n))) :
    Decidable (PrefixOrderedVerts n l) :=
  decidable_of_iff
    (∀ j : Fin l.length, l[j.val].val < n →
      l[j.val].val = 0 ∨ ⟨l[j.val].val - 1, by omega⟩ ∈ l.take j.val)
    (prefixOrderedVerts_iff_fin n l).symm

lemma mem_take_iff_idxOf_lt {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) {x : α} (hx : x ∈ l) (j : ℕ) : x ∈ l.take j ↔ l.idxOf x < j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h
    rw [List.length_take] at hi; rw [List.getElem_take] at heq
    rw [← heq, hnd.idxOf_getElem i (by omega)]; omega
  · have hix := List.idxOf_lt_length_of_mem hx
    refine List.mem_iff_getElem.mpr ⟨l.idxOf x, by rw [List.length_take]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_idxOf hix]

theorem prefixOrderedEnds_append_singleton {n : ℕ} (l : List (Fin (2 * n)))
    (v' : Fin (2 * n)) :
    PrefixOrderedEnds n (l ++ [v']) ↔
      PrefixOrderedEnds n l ∧ (v'.val < n ∨ ⟨v'.val - n, by omega⟩ ∈ l.toFinset) := by
  refine ⟨fun h ↦ ⟨fun j hj hge ↦ ?_, ?_⟩, fun ⟨hl, hv⟩ j hj hge ↦ ?_⟩
  · have h1 := h j (by simp; omega) (by rw [List.getElem_append_left hj]; exact hge)
    simp only [List.take_append_of_le_length (le_of_lt hj), List.getElem_append_left hj] at h1
    exact h1
  · by_cases hvlt : v'.val < n; · exact Or.inl hvlt
    right; have h1 := h l.length (by simp) (by simp; omega)
    simp only [List.take_left, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_singleton] at h1; exact List.mem_toFinset.mpr h1
  · by_cases hjl : j < l.length
    · have h1 := hl j hjl (by simp only [List.getElem_append_left hjl] at hge; exact hge)
      simp only [List.take_append_of_le_length (le_of_lt hjl), List.getElem_append_left hjl]
      exact h1
    · have hj_eq : j = l.length := by simp at hj; omega
      subst hj_eq; simp only [List.take_left, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_singleton] at hge ⊢
      exact List.mem_toFinset.mp (hv.resolve_left (by omega))

theorem prefixOrderedVerts_append_singleton {n : ℕ} (l : List (Fin (2 * n)))
    (v' : Fin (2 * n)) :
    PrefixOrderedVerts n (l ++ [v']) ↔
      PrefixOrderedVerts n l ∧
        (v'.val < n → v'.val = 0 ∨ ⟨v'.val - 1, by omega⟩ ∈ l.toFinset) := by
  refine ⟨fun h ↦ ⟨fun j hj hlt ↦ ?_, fun hvlt ↦ ?_⟩, fun ⟨hl, hv⟩ j hj hlt ↦ ?_⟩
  · have h1 := h j (by simp; omega) (by rw [List.getElem_append_left hj]; exact hlt)
    simp only [List.take_append_of_le_length (le_of_lt hj), List.getElem_append_left hj] at h1
    exact h1
  · have h1 := h l.length (by simp) (by simp [hvlt])
    simp only [List.take_left, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_singleton] at h1
    exact h1.elim Or.inl (fun hm ↦ Or.inr (List.mem_toFinset.mpr hm))
  · by_cases hjl : j < l.length
    · have h1 := hl j hjl (by simp only [List.getElem_append_left hjl] at hlt; exact hlt)
      simp only [List.take_append_of_le_length (le_of_lt hjl), List.getElem_append_left hjl]
      exact h1
    · have hj_eq : j = l.length := by simp at hj; omega
      subst hj_eq; simp only [List.take_left, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_singleton] at hlt ⊢
      simpa [List.mem_toFinset] using hv hlt

theorem prefixOrderedEnds_iff_idxOf {n : ℕ} {l : List (Fin (2 * n))}
    (hnd : l.Nodup) (huniv : ∀ x, x ∈ l) :
    PrefixOrderedEnds n l ↔
      ∀ i : Fin n, l.idxOf ⟨i.val, by omega⟩ < l.idxOf ⟨i.val + n, by omega⟩ := by
  refine ⟨fun h i ↦ ?_, fun h j hj hge ↦ ?_⟩
  · have hj := List.idxOf_lt_length_of_mem (huniv ⟨i.val + n, by omega⟩)
    have hmem := h _ hj (by rw [List.getElem_idxOf hj]; simp)
    simp only [List.getElem_idxOf hj] at hmem
    have hsub : (⟨(⟨i.val + n, by omega⟩ : Fin (2 * n)).val - n, by omega⟩ : Fin (2 * n)) =
        ⟨i.val, by omega⟩ := Fin.ext (by simp)
    rw [hsub, mem_take_iff_idxOf_lt hnd (huniv ⟨i.val, by omega⟩)] at hmem; exact hmem
  · let i : Fin n := ⟨l[j].val - n, by have := l[j].isLt; omega⟩
    have hj_idx : l.idxOf ⟨i.val + n, by omega⟩ = j := by
      rw [← show l[j] = ⟨i.val + n, by omega⟩ from Fin.ext (by simp [i]; omega)]
      exact hnd.idxOf_getElem j hj
    have hsub : (⟨l[j].val - n, by omega⟩ : Fin (2 * n)) = ⟨i.val, by omega⟩ := rfl
    rw [hsub]
    exact (mem_take_iff_idxOf_lt hnd (huniv _) j).mpr (by have hi := h i; rwa [hj_idx] at hi)

theorem prefixOrderedVerts_idxOf_lt {n : ℕ} {l : List (Fin (2 * n))}
    (hnd : l.Nodup) (hp : PrefixOrderedVerts n l) :
    ∀ {a b : Fin (2 * n)}, a.val < b.val → b.val < n → b ∈ l → a ∈ l ∧ l.idxOf a < l.idxOf b := by
  intro a b hab hbn hb
  suffices h : ∀ d (a : Fin (2 * n)), a.val + d < n →
      ∀ (b : Fin (2 * n)), b.val = a.val + d → 0 < d → b ∈ l → a ∈ l ∧ l.idxOf a < l.idxOf b from
    h (b.val - a.val) a (by omega) b (by omega) (by omega) hb
  intro d; induction d with
  | zero => intro _ _ _ _ h0; omega
  | succ d ih =>
    intro a had b hba _ hb
    have hj := List.idxOf_lt_length_of_mem hb; have hget := List.getElem_idxOf hj
    rcases hp (l.idxOf b) hj (by rw [hget]; omega) with h0 | hmem
    · rw [hget] at h0; omega
    · let prev : Fin (2 * n) := ⟨b.val - 1, by omega⟩
      have hprev_eq : (⟨l[l.idxOf b].val - 1, by omega⟩ : Fin (2 * n)) = prev :=
        Fin.ext (by simp [prev, hget])
      rw [hprev_eq] at hmem
      have hprev_mem : prev ∈ l := List.mem_of_mem_take hmem
      have hprev_idx : l.idxOf prev < l.idxOf b := (mem_take_iff_idxOf_lt hnd hprev_mem _).mp hmem
      cases d with
      | zero =>
        have he : a = prev := Fin.ext (by simp [prev]; omega)
        exact ⟨he ▸ hprev_mem, he ▸ hprev_idx⟩
      | succ _ =>
        obtain ⟨hm, hi'⟩ := ih a (by omega) prev (by simp [prev]; omega) (by omega) hprev_mem
        exact ⟨hm, hi'.trans hprev_idx⟩

/-- Greedily constructs tail cycles of `σ` using selector `nh`. -/
def buildCyclesWith {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n)))
    (hist : List (Fin (2 * n))) : List (List (Fin (2 * n))) :=
  match nh hist with
  | none => []
  | some a => if _ha : a ∉ hist then
      let c := permOrbitCycle σ a; c :: buildCyclesWith σ nh (hist ++ c) else []
termination_by 2 * n - hist.toFinset.card
decreasing_by
  have ha_mem : a ∈ (hist ++ permOrbitCycle σ a).toFinset :=
    List.mem_toFinset.mpr (List.mem_append_right _ (permOrbitCycle_mem_self σ a))
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx ↦ List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)),
      fun heq ↦ _ha (List.mem_toFinset.mp (heq ▸ ha_mem))⟩)
  have hle : (hist ++ permOrbitCycle σ a).toFinset.card ≤ 2 * n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * n))
  omega

theorem buildCyclesWith_none {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n))) {hist : List (Fin (2 * n))}
    (h : nh hist = none) : buildCyclesWith σ nh hist = [] := by rw [buildCyclesWith, h]

theorem buildCyclesWith_some_mem {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n))) {hist : List (Fin (2 * n))}
    {a : Fin (2 * n)} (h : nh hist = some a) (ha : a ∈ hist) :
    buildCyclesWith σ nh hist = [] := by rw [buildCyclesWith, h]; simp [ha]

theorem buildCyclesWith_some_not_mem {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n))) {hist : List (Fin (2 * n))}
    {a : Fin (2 * n)} (h : nh hist = some a) (ha : a ∉ hist) :
    buildCyclesWith σ nh hist =
      permOrbitCycle σ a :: buildCyclesWith σ nh (hist ++ permOrbitCycle σ a) := by
  rw [buildCyclesWith, h]; simp [ha]

/-- Tail cycle-head condition for selector `nh`. -/
def IsTailWith {n : ℕ} (nh : List (Fin (2 * n)) → Option (Fin (2 * n))) :
    List (Fin (2 * n)) → List (List (Fin (2 * n))) → Prop
  | _, [] => True
  | hist, c :: cs => ∃ hc : c ≠ [], nh hist = some (c.head hc) ∧ IsTailWith nh (hist ++ c) cs

private theorem buildCyclesWith_props {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n)))
    (hvalid : ∀ hist : List (Fin (2 * n)), hist ≠ [] → hist.Nodup → hist.toFinset ≠ Finset.univ →
      (∀ x, x ∈ hist ↔ σ x ∈ hist) → ∃ a, nh hist = some a ∧ a ∉ hist) :
    ∀ (m : ℕ) (hist : List (Fin (2 * n))), 2 * n - hist.toFinset.card ≤ m →
      hist ≠ [] → hist.Nodup → (∀ x, x ∈ hist ↔ σ x ∈ hist) →
      (∀ c ∈ buildCyclesWith σ nh hist, c ≠ []) ∧
      (hist ++ (buildCyclesWith σ nh hist).flatten).Nodup ∧
      (hist ++ (buildCyclesWith σ nh hist).flatten).toFinset = Finset.univ ∧
      IsTailWith nh hist (buildCyclesWith σ nh hist) ∧
      (∀ x, cycleListPerm (buildCyclesWith σ nh hist) x = if x ∈ hist then x else σ x)
  | m, hist, hm, hne, hnd, hclosed => by
    by_cases huniv : hist.toFinset = Finset.univ
    · have hc : ∀ x, x ∈ hist := fun x ↦ List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)
      cases hnh : nh hist with
      | none =>
        rw [buildCyclesWith_none σ nh hnh]
        exact ⟨by simp, by simpa using hnd, by simpa using huniv, trivial, fun x ↦ by simp [hc x]⟩
      | some a =>
        rw [buildCyclesWith_some_mem σ nh hnh (hc a)]
        exact ⟨by simp, by simpa using hnd, by simpa using huniv, trivial, fun x ↦ by simp [hc x]⟩
    · obtain ⟨a, ha, ha_not⟩ := hvalid hist hne hnd huniv hclosed
      rw [buildCyclesWith_some_not_mem σ nh ha ha_not]
      have hc_ne := permOrbitCycle_ne_nil σ a; have hc_closed := permOrbitCycle_mem_inv σ a
      have hc_disj : ∀ x ∈ permOrbitCycle σ a, x ∉ hist := fun x hx hxh ↦
        permOrbitCycle_disjoint_of_closed (by simpa [List.mem_toFinset] using hclosed)
          (by simpa [List.mem_toFinset] using ha_not) x hx (List.mem_toFinset.mpr hxh)
      have hnd' : (hist ++ permOrbitCycle σ a).Nodup := List.nodup_append.mpr
        ⟨hnd, permOrbitCycle_nodup σ a, fun x hx y hy hxy ↦ hc_disj y hy (hxy ▸ hx)⟩
      have hcard_lt : hist.toFinset.card < (hist ++ permOrbitCycle σ a).toFinset.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx ↦ List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)),
            fun heq ↦ ha_not (List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr
              (List.mem_append_right _ (permOrbitCycle_mem_self σ a))))⟩)
      have hle : (hist ++ permOrbitCycle σ a).toFinset.card ≤ 2 * n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * n))
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ :=
        buildCyclesWith_props σ nh hvalid m' (hist ++ permOrbitCycle σ a) (by omega)
          (by simp [hne]) hnd' (fun x ↦ by simp only [List.mem_append, hclosed x, hc_closed x])
      refine ⟨fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hc_ne) (ih1 d),
        by simpa only [List.flatten_cons, List.append_assoc] using ih2,
        by simpa only [List.flatten_cons, List.append_assoc] using ih3,
        ⟨hc_ne, by rw [permOrbitCycle_head, ha], ih4⟩, fun x ↦ ?_⟩
      rw [cycleListPerm_cons, Equiv.Perm.coe_mul, Function.comp_apply, ih5 x,
        permOrbitCycle_singleCyclePerm]
      by_cases hxh : x ∈ hist
      · simp only [hxh, List.mem_append_left _ hxh, ↓reduceIte, ite_eq_right_iff]
        exact fun hxc ↦ (hc_disj x hxc hxh).elim
      · by_cases hxc : x ∈ permOrbitCycle σ a
        · simp only [hxh, List.mem_append_right _ hxc, ↓reduceIte]
          exact ite_eq_left_iff.mpr fun h ↦ (h hxc).elim
        · have hσx : σ x ∉ permOrbitCycle σ a := fun h ↦ hxc ((hc_closed x).mpr h)
          simp only [hxh, List.mem_append, hxc, or_self, ↓reduceIte]
          exact ite_eq_right_iff.mpr fun h ↦ (hσx h).elim

theorem buildCyclesWith_full {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin (2 * n)))
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n)))
    (hvalid : ∀ hist : List (Fin (2 * n)), hist ≠ [] → hist.Nodup → hist.toFinset ≠ Finset.univ →
      (∀ x, x ∈ hist ↔ σ x ∈ hist) → ∃ a, nh hist = some a ∧ a ∉ hist) :
    let c₀ := permOrbitCycle σ ⟨0, by omega⟩
    let cs := c₀ :: buildCyclesWith σ nh c₀
    (∀ c ∈ cs, c ≠ []) ∧ cs.flatten.Nodup ∧ (∀ x, x ∈ cs.flatten) ∧
      IsTailWith nh c₀ (buildCyclesWith σ nh c₀) ∧ cycleListPerm cs = σ := by
  set c₀ := permOrbitCycle σ ⟨0, by omega⟩; have hc₀_ne := permOrbitCycle_ne_nil σ ⟨0, by omega⟩
  obtain ⟨hne_r, hnd_r, hfin_r, htail_r, hperm_r⟩ := buildCyclesWith_props σ nh hvalid (2 * n) c₀
    (by omega) hc₀_ne (permOrbitCycle_nodup σ ⟨0, by omega⟩)
    (permOrbitCycle_mem_inv σ ⟨0, by omega⟩)
  refine ⟨fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hc₀_ne) (hne_r d),
    by simpa [List.flatten_cons] using hnd_r,
    fun x ↦ by rw [← List.mem_toFinset, List.flatten_cons, hfin_r]; exact Finset.mem_univ x,
    htail_r, ?_⟩
  ext x; rw [cycleListPerm_cons, Equiv.Perm.coe_mul, Function.comp_apply, hperm_r x,
    permOrbitCycle_singleCyclePerm]
  by_cases hxc : x ∈ c₀
  · simp [c₀, hxc]
  · have hσx0 : σ x ∉ c₀ := fun h ↦ hxc ((permOrbitCycle_mem_inv σ ⟨0, by omega⟩ x).mpr h)
    simp [c₀, hxc, hσx0]

private theorem isTailWith_append_singleton {n : ℕ}
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n))) :
    ∀ (cs : List (List (Fin (2 * n)))) (hist : List (Fin (2 * n))) (v' : Fin (2 * n)),
      IsTailWith nh hist (cs ++ [[v']]) ↔ IsTailWith nh hist cs ∧ nh (hist ++ cs.flatten) = some v'
  | [], _, _ => by simp [IsTailWith]
  | c :: cs, hist, v' => by
    rw [List.cons_append, IsTailWith, IsTailWith, isTailWith_append_singleton nh cs (hist ++ c) v']
    simp only [List.flatten_cons, List.append_assoc]; tauto

private theorem isTailWith_appendToLastCycle {n : ℕ}
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n))) :
    ∀ (hist : List (Fin (2 * n))) (cs : List (List (Fin (2 * n)))) (v' : Fin (2 * n)),
      cs ≠ [] → (∀ c ∈ cs, c ≠ []) →
      (IsTailWith nh hist (appendToLastCycle cs v') ↔ IsTailWith nh hist cs)
  | _, [], _, hcs, _ => (hcs rfl).elim
  | hist, [c], v', _, hne => by
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil (hne c (List.mem_cons_self ..))
    rw [appendToLastCycle_singleton]; simp [IsTailWith]
  | hist, c :: d :: ds, v', _, hne => by
    rw [appendToLastCycle_cons_cons, IsTailWith, IsTailWith,
      isTailWith_appendToLastCycle nh (hist ++ c) (d :: ds) v' (by simp)
        (fun e he ↦ hne e (List.mem_cons_of_mem c he))]

private theorem isTailWith_map_cos2NextHead {n : ℕ} (P : Pairing n) (φ : Equiv.Perm (Fin (2 * n)))
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n))) :
    ∀ (cs : List (List (Fin (2 * n)))) (hist : List (Fin (2 * n))),
      hist ≠ [] → IsTailWith nh hist cs →
      (∀ p c ds, hist ++ cs.flatten = p ++ c ++ ds → p ≠ [] → ∀ hc : c ≠ [],
        nh p = some (c.head hc) →
        cos2NextHead? P (p.map φ).toFinset = some (φ (c.head hc))) →
      IsTailWith (fun h ↦ cos2NextHead? P h.toFinset) (hist.map φ) (cs.map (List.map φ))
  | [], _, _, _, _ => trivial
  | c :: cs, hist, hne_hist, ⟨hc, hnext, htail⟩, hbridge => by
    have hc' : c.map φ ≠ [] := by simpa using hc
    refine ⟨hc', ?_, ?_⟩
    · rw [List.head_map]; exact hbridge hist c cs.flatten (by simp) hne_hist hc hnext
    · rw [← List.map_append]
      exact isTailWith_map_cos2NextHead P φ nh cs (hist ++ c) (by simp [hne_hist]) htail
        fun p d ds heq hp hd hnp ↦ hbridge p d ds (by simpa [List.append_assoc] using heq) hp hd hnp

theorem exists_cut_of_connected {n : ℕ} (P : Pairing n) {σ : Equiv.Perm (Fin (2 * n))}
    (hconn : IsConnectedPerm P σ) {V : Finset (Fin (2 * n))} (hne : V.Nonempty)
    (huniv : V ≠ Finset.univ) (hclosed : ∀ x, x ∈ V ↔ σ x ∈ V) : ∃ u ∈ V, P.bar u ∉ V := by
  by_contra hnone; push Not at hnone; obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin (2 * n), y₀ ∉ V := by
    by_contra hall; push Not at hall; exact huniv (Finset.eq_univ_of_forall hall)
  rw [isConnectedPerm_def, permPairRel_def] at hconn
  have hpres : ∀ x y, Relation.EqvGen (fun a b ↦ b = σ a ∨ b = P.bar a) x y → (x ∈ V ↔ y ∈ V) := by
    intro x y hxy; induction hxy with
    | rel u _ huv =>
      rcases huv with rfl | rfl
      · exact hclosed u
      · exact ⟨hnone u, fun h ↦ by simpa using hnone _ h⟩
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  exact hy₀ ((hpres x₀ y₀ (hconn x₀ y₀)).mp hx₀)

private lemma cos2NextHead?_valid_of_connected {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))}
    (hconn : IsConnectedPerm (canonicalPairing n) σ) :
    ∀ hist : List (Fin (2 * n)), hist ≠ [] → hist.Nodup → hist.toFinset ≠ Finset.univ →
      (∀ x, x ∈ hist ↔ σ x ∈ hist) →
      ∃ a, cos2NextHead? (canonicalPairing n) hist.toFinset = some a ∧ a ∉ hist :=
  fun hist hne _ huniv hclosed ↦ by
    obtain ⟨u, hu, hbu⟩ := exists_cut_of_connected (canonicalPairing n) hconn
      ⟨_, List.mem_toFinset.mpr (List.head_mem hne)⟩ huniv
      (fun x ↦ by simpa [List.mem_toFinset] using hclosed x)
    let avail := hist.toFinset.filter (fun u ↦ (canonicalPairing n).bar u ∉ hist.toFinset)
    have hav : avail.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, hbu⟩⟩
    have hm := Finset.mem_filter.mp (Finset.min'_mem avail hav)
    refine ⟨(canonicalPairing n).bar (avail.min' hav), (cos2NextHead?_eq_some_iff _ _ _).mpr
      ⟨by simpa using hm.2, by simpa using hm.1, fun w hw hnw ↦ by
        simpa using Finset.min'_le avail w (Finset.mem_filter.mpr ⟨hw, hnw⟩)⟩,
      by simpa [List.mem_toFinset] using hm.2⟩

private def IsLocalCoS2 {n : ℕ} (hn : 0 < n) (P : Pairing n) : List (List (Fin (2 * n))) → Prop
  | [] => False
  | c₀ :: rest => (∀ c ∈ c₀ :: rest, c ≠ []) ∧ (c₀ :: rest).flatten.Nodup ∧
      (∃ hc₀ : c₀ ≠ [], c₀.head hc₀ = ⟨0, by omega⟩) ∧
      IsTailWith (fun h ↦ cos2NextHead? P h.toFinset) c₀ rest

private theorem isLocalCoS2_step_iff {n : ℕ} (hn : 0 < n) (P : Pairing n) (b : Bool)
    (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ []) (v' : Fin (2 * n)) :
    IsLocalCoS2 hn P (if b then cs ++ [[v']] else appendToLastCycle cs v') ↔
      IsLocalCoS2 hn P cs ∧ v' ∉ cs.flatten ∧
        (b = true → cos2NextHead? P cs.flatten.toFinset = some v') := by
  obtain ⟨c₀, tl, rfl⟩ := List.exists_cons_of_ne_nil hcs
  have hc₀_ne : c₀ ≠ [] := hne c₀ (List.mem_cons_self ..)
  have hnd_snoc : ∀ l : List (Fin (2 * n)), (l ++ [v']).Nodup ↔ l.Nodup ∧ v' ∉ l := fun l ↦ by
    rw [List.nodup_append]
    simp only [List.nodup_singleton, List.mem_singleton, forall_eq, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hv ↦ h2 v' hv rfl⟩,
      fun ⟨h1, hv⟩ ↦ ⟨h1, fun _ ha he ↦ hv (he ▸ ha)⟩⟩
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, and_true, forall_true_left]
  · have hnd : (appendToLastCycle (c₀ :: tl) v').flatten.Nodup ↔
        (c₀ :: tl).flatten.Nodup ∧ v' ∉ (c₀ :: tl).flatten := by
      rw [flatten_appendToLastCycle]; exact hnd_snoc _
    have hne' : ∀ c ∈ appendToLastCycle (c₀ :: tl) v', c ≠ [] := fun c hc ↦ by
      rw [mem_appendToLastCycle_iff _ (by simp)] at hc
      exact hc.elim (fun h ↦ hne c (List.dropLast_subset _ h)) (fun h ↦ by simp [h])
    cases tl with
    | nil =>
      obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc₀_ne
      rw [appendToLastCycle_singleton] at hnd hne' ⊢; simp only [IsLocalCoS2] at hnd ⊢; rw [hnd]
      have hhd : (∃ hc : a :: l ++ [v'] ≠ [], (a :: l ++ [v']).head hc = ⟨0, by omega⟩) ↔
          (∃ hc : a :: l ≠ [], (a :: l).head hc = ⟨0, by omega⟩) := by simp
      rw [hhd]; tauto
    | cons d ds =>
      rw [appendToLastCycle_cons_cons] at hnd hne' ⊢; simp only [IsLocalCoS2] at hnd ⊢
      rw [hnd, isTailWith_appendToLastCycle _ c₀ (d :: ds) v' (by simp)
        (fun e he ↦ hne e (List.mem_cons_of_mem c₀ he))]; tauto
  · have hnd : ((c₀ :: tl) ++ [[v']]).flatten.Nodup ↔
        (c₀ :: tl).flatten.Nodup ∧ v' ∉ (c₀ :: tl).flatten := by
      rw [List.flatten_append, List.flatten_singleton]; exact hnd_snoc _
    have hne' : ∀ c ∈ (c₀ :: tl) ++ [[v']], c ≠ [] := fun c hc ↦
      (List.mem_append.mp hc).elim (hne c) (fun h ↦ by simp at h; simp [h])
    rw [List.cons_append] at hnd hne' ⊢; simp only [IsLocalCoS2] at hnd ⊢
    rw [hnd, isTailWith_append_singleton, List.flatten_cons]; tauto

private theorem evalStepSeq_cos2Step_iff_isLocalCoS2 {n : ℕ} (hn : 0 < n) (P : Pairing n) :
    ∀ {k : ℕ} (w : WalkStepSeq n k),
      (∃ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩ (cos2Step P) w = some s) ↔
        w.1 = ⟨0, by omega⟩ ∧ IsLocalCoS2 hn P (walkCycles w)
  | 0, (v₀, _) => by
    rw [evalStepSeq_zero, walkCycles_zero]; split_ifs with hv₀
    · exact ⟨fun _ ↦ ⟨hv₀, by simp [IsLocalCoS2, IsTailWith, hv₀]⟩, fun _ ↦ ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨_, hs⟩ ↦ by simp at hs, fun h ↦ (hv₀ h.1).elim⟩
  | k + 1, (v₀, steps) => by
    have ih := evalStepSeq_cos2Step_iff_isLocalCoS2 hn P (v₀, Fin.init steps)
    obtain ⟨hne, hmem⟩ := walkCycles_nonempty (v₀, Fin.init steps)
    rw [evalStepSeq_succ, walkCycles_succ]; set cs := walkCycles (v₀, Fin.init steps)
    rcases steps (Fin.last k) with ⟨b, v'⟩; dsimp only
    have hm := isLocalCoS2_step_iff hn P b cs hne hmem v'
    constructor
    · rintro ⟨s', hev⟩
      cases hprev : evalStepSeq _ (cos2Step P) (v₀, Fin.init steps) with
      | none => rw [hprev] at hev; simp at hev
      | some s =>
        rw [hprev] at hev; obtain ⟨hv₀, hmt⟩ := ih.mp ⟨s, hprev⟩
        have hvis := ((evalStepSeq_cos2Step_spec hn P _).2 s hprev).1
        refine ⟨hv₀, hm.mpr ⟨hmt, ?_, ?_⟩⟩
        · rw [← List.mem_toFinset, ← hvis]; cases b
          · exact ((cos2Step_false_eq_some_iff P s v' s').mp hev).1
          · exact ((cos2Step_true_eq_some_iff P s v' s').mp hev).1
        · rintro rfl; rw [← hvis]; exact ((cos2Step_true_eq_some_iff P s v' s').mp hev).2.1
    · rintro ⟨hv₀, hmt'⟩; obtain ⟨hmt, hnv, hnh⟩ := hm.mp hmt'
      obtain ⟨s, hprev⟩ := ih.mpr ⟨hv₀, hmt⟩
      obtain ⟨hvis, _, _, hhm⟩ := (evalStepSeq_cos2Step_spec hn P _).2 s hprev
      rw [hprev]; have hnv' : v' ∉ s.visited := by rw [hvis, List.mem_toFinset]; exact hnv
      cases b
      · exact ⟨⟨s.head, v', insert v' s.visited⟩,
          (cos2Step_false_eq_some_iff P s v' _).mpr ⟨hnv', fun heq ↦ hnv' (heq ▸ hhm), rfl⟩⟩
      · exact ⟨⟨v', v', insert v' s.visited⟩,
          (cos2Step_true_eq_some_iff P s v' _).mpr ⟨hnv', hvis ▸ hnh rfl, rfl⟩⟩

private theorem isCoS2CycleList_iff_isLocalCoS2 {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (cs : List (List (Fin (2 * n)))) (hne : ∀ c ∈ cs, c ≠ []) (hlen_pos : 0 < cs.flatten.length) :
    IsCoS2CycleList hn P cs ↔ IsLocalCoS2 hn P cs := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen_pos)
  obtain ⟨w, hw⟩ := cyclesToWalkSeq m cs hne hm
  have hs1 := (evalStepSeq_cos2Step_spec hn P w).1
  have hs2 := evalStepSeq_cos2Step_iff_isLocalCoS2 hn P w
  rw [hw] at hs1 hs2; obtain ⟨cs_tl, tl, hhd⟩ := walkCycles_head_eq w; rw [hw] at hhd
  constructor
  · exact fun h ↦ (hs2.mp (hs1.mpr ⟨walkCycles_head_zero_of_isCoS2 (hw ▸ h), h⟩)).2
  · intro hcs; cases cs with
    | nil => exact hcs.elim
    | cons c₀ rest =>
      have hcs' := hcs
      obtain ⟨_, _, ⟨hc₀, hc₀_hd⟩, _⟩ := hcs'
      have hhd' := List.cons.inj hhd
      have hw0 : w.1 = ⟨0, by omega⟩ := by
        have hwc : w.1 = c₀.head hc₀ := by
          cases c₀ with
          | nil => exact (hc₀ rfl).elim
          | cons _ _ => exact (List.cons.inj hhd'.1).1.symm
        exact hwc.trans hc₀_hd
      exact (hs1.mp (hs2.mpr ⟨hw0, hcs⟩)).2

/-- Canonical CoS-2 cycle decomposition under `canonicalPairing n`. -/
def cos2WalkCycles (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : List (List (Fin (2 * n))) :=
  if hn : 0 < n then
    let c₀ := permOrbitCycle σ ⟨0, by omega⟩
    c₀ :: buildCyclesWith σ (fun hist ↦ cos2NextHead? (canonicalPairing n) hist.toFinset) c₀
  else []

@[simp] theorem cos2WalkCycles_zero (σ : Equiv.Perm (Fin (2 * 0))) :
    cos2WalkCycles 0 σ = [] := by dsimp only [cos2WalkCycles]; simp

theorem cos2WalkCycles_spec {n : ℕ} (hn : 0 < n) {σ : Equiv.Perm (Fin (2 * n))}
    (hconn : IsConnectedPerm (canonicalPairing n) σ) :
    IsCoS2CycleList hn (canonicalPairing n) (cos2WalkCycles n σ) ∧
    (∀ x : Fin (2 * n), x ∈ (cos2WalkCycles n σ).flatten) ∧
    cycleListPerm (cos2WalkCycles n σ) = σ := by
  dsimp only [cos2WalkCycles]; split_ifs
  obtain ⟨hne_all, hnd_all, huniv_all, htail, hperm⟩ :=
    buildCyclesWith_full hn σ _ (cos2NextHead?_valid_of_connected hconn)
  have hlen_pos : 0 < (_ :: _).flatten.length :=
    List.length_pos_of_ne_nil (List.ne_nil_of_mem (huniv_all ⟨0, by omega⟩))
  exact ⟨(isCoS2CycleList_iff_isLocalCoS2 hn (canonicalPairing n) _ hne_all hlen_pos).mpr
    ⟨hne_all, hnd_all, ⟨permOrbitCycle_ne_nil σ _, permOrbitCycle_head σ _⟩, htail⟩,
    huniv_all, hperm⟩

private theorem buildCyclesWith_eq_of_isTailWith {n : ℕ} (P : Pairing n)
    (cs_full : List (List (Fin (2 * n)))) (hnd_full : cs_full.flatten.Nodup) :
    ∀ (rest : List (List (Fin (2 * n)))) (hist : List (Fin (2 * n))),
      (∀ d ∈ rest, d ∈ cs_full) → (∀ d ∈ rest, d ≠ []) →
      IsTailWith (fun h ↦ cos2NextHead? P h.toFinset) hist rest →
      (hist ++ rest.flatten).toFinset = Finset.univ →
      buildCyclesWith (cycleListPerm cs_full) (fun h ↦ cos2NextHead? P h.toFinset) hist = rest
  | [], hist, _, _, _, huniv =>
    have hV : hist.toFinset = Finset.univ := by simpa using huniv
    buildCyclesWith_none _ _ ((cos2NextHead?_eq_none_iff P hist.toFinset).mpr fun u _ ↦
      hV ▸ Finset.mem_univ _)
  | d :: ds, hist, hsub, hne, ⟨hd_ne, hd_next, htail⟩, huniv => by
    rw [buildCyclesWith_some_not_mem _ _ hd_next
      (by simpa [List.mem_toFinset] using cos2NextHead?_not_mem hd_next),
      permOrbitCycle_cycleListPerm hnd_full (hsub d (List.mem_cons_self ..)) hd_ne]
    congr 1; exact buildCyclesWith_eq_of_isTailWith P cs_full hnd_full ds (hist ++ d)
      (fun e he ↦ hsub e (List.mem_cons_of_mem d he))
      (fun e he ↦ hne e (List.mem_cons_of_mem d he)) htail
      (by simpa [List.flatten_cons, List.append_assoc] using huniv)

theorem cos2WalkCycles_cycleListPerm {n : ℕ} (hn : 0 < n) {cs : List (List (Fin (2 * n)))}
    (hne : ∀ c ∈ cs, c ≠ []) (hcan : IsCoS2CycleList hn (canonicalPairing n) cs)
    (huniv : ∀ x : Fin (2 * n), x ∈ cs.flatten) :
    cos2WalkCycles n (cycleListPerm cs) = cs := by
  have hlen_pos : 0 < cs.flatten.length :=
    List.length_pos_of_ne_nil (List.ne_nil_of_mem (huniv ⟨0, by omega⟩))
  have hloc := (isCoS2CycleList_iff_isLocalCoS2 hn (canonicalPairing n) cs hne hlen_pos).mp hcan
  cases cs with
  | nil => exact hloc.elim
  | cons c₀ rest =>
    obtain ⟨_, hnd, ⟨hc₀_ne, hc₀_hd⟩, htail⟩ := hloc
    dsimp only [cos2WalkCycles]; split_ifs
    have hc₀_eq : permOrbitCycle (cycleListPerm (c₀ :: rest)) ⟨0, by omega⟩ = c₀ := by
      rw [← hc₀_hd]; exact permOrbitCycle_cycleListPerm hnd (List.mem_cons_self ..) hc₀_ne
    rw [hc₀_eq]; congr 1
    exact buildCyclesWith_eq_of_isTailWith (canonicalPairing n) (c₀ :: rest) hnd rest c₀
      (fun e he ↦ List.mem_cons_of_mem c₀ he) (fun e he ↦ hne e (List.mem_cons_of_mem c₀ he))
      htail (Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (by
        simpa [List.flatten_cons] using huniv x))

theorem cos2WalkCycles_conj_map {n : ℕ} (hn : 0 < n) {σ : Equiv.Perm (Fin (2 * n))}
    (nh : List (Fin (2 * n)) → Option (Fin (2 * n)))
    (hvalid : ∀ hist : List (Fin (2 * n)), hist ≠ [] → hist.Nodup →
      hist.toFinset ≠ Finset.univ → (∀ x, x ∈ hist ↔ σ x ∈ hist) →
      ∃ a, nh hist = some a ∧ a ∉ hist)
    (b : Hyperoctahedral n)
    (hb0 : hyperoctahedralVertAction n b ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hbridge : ∀ p c ds,
      (permOrbitCycle σ ⟨0, by omega⟩ ::
        buildCyclesWith σ nh (permOrbitCycle σ ⟨0, by omega⟩)).flatten =
        p ++ c ++ ds → p ≠ [] → ∀ hc : c ≠ [], nh p = some (c.head hc) →
      cos2NextHead? (canonicalPairing n) (p.map (hyperoctahedralVertAction n b)).toFinset =
        some (hyperoctahedralVertAction n b (c.head hc))) :
    let cs := permOrbitCycle σ ⟨0, by omega⟩ ::
      buildCyclesWith σ nh (permOrbitCycle σ ⟨0, by omega⟩)
    cos2WalkCycles n (hyperoctahedralConj b σ) =
      cs.map (List.map (hyperoctahedralVertAction n b)) := by
  set c₀ := permOrbitCycle σ ⟨0, by omega⟩; set rest := buildCyclesWith σ nh c₀
  set φ := hyperoctahedralVertAction n b
  obtain ⟨hne_all, hnd_all, huniv_all, htail_r, hperm_cs⟩ :=
    buildCyclesWith_full hn σ nh hvalid
  have hpart : IsCyclePartition n (c₀ :: rest) :=
    (isCyclePartition_def n _).mpr ⟨hne_all, hnd_all, by
      rw [← List.toFinset_card_of_nodup hnd_all, Finset.eq_univ_of_forall fun x ↦
        List.mem_toFinset.mpr (huniv_all x), Finset.card_univ, Fintype.card_fin]⟩
  have hconj : cycleListPerm ((c₀ :: rest).map (List.map φ)) = hyperoctahedralConj b σ := by
    rw [cycleListPerm_map_of_partition φ hpart, hperm_cs]; rfl
  have hne_map : ∀ c ∈ (c₀ :: rest).map (List.map φ), c ≠ [] := fun c hc ↦
    let ⟨d, hd, h⟩ := List.mem_map.mp hc; by simpa [← h] using hne_all d hd
  have hnd_map : ((c₀ :: rest).map (List.map φ)).flatten.Nodup := by
    rw [flatten_map_map]; exact hnd_all.map φ.injective
  have huniv_map : ∀ x, x ∈ ((c₀ :: rest).map (List.map φ)).flatten := fun x ↦ by
    rw [flatten_map_map]; exact List.mem_map.mpr ⟨φ⁻¹ x, huniv_all _, by simp⟩
  have hlen_pos : 0 < ((c₀ :: rest).map (List.map φ)).flatten.length :=
    List.length_pos_of_ne_nil (List.ne_nil_of_mem (huniv_map ⟨0, by omega⟩))
  have htail_map := isTailWith_map_cos2NextHead (canonicalPairing n) φ nh rest c₀
    (permOrbitCycle_ne_nil σ _) htail_r fun p d ds heq hp hd hnp ↦
      hbridge p d ds (by simpa [List.flatten_cons] using heq) hp hd hnp
  have hc₀_hd : ∃ hc : c₀.map φ ≠ [], (c₀.map φ).head hc = ⟨0, by omega⟩ :=
    ⟨by simpa using permOrbitCycle_ne_nil σ _, by rw [List.head_map, permOrbitCycle_head, hb0]⟩
  have hcan_map := (isCoS2CycleList_iff_isLocalCoS2 hn (canonicalPairing n) _ hne_map hlen_pos).mpr
    ⟨hne_map, hnd_map, hc₀_hd, htail_map⟩
  rw [← hconj]; exact cos2WalkCycles_cycleListPerm hn hne_map hcan_map huniv_map

theorem nodup_getElem_succ_not_mem_take {α : Type*} {l : List α} (hnd : l.Nodup)
    {k : ℕ} (hk1 : k + 1 < l.length) : l[k + 1] ∉ l.take (k + 1) := by
  intro hmem; obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  have hil : i < l.length := by rw [List.length_take] at hi; omega
  rw [List.getElem_take] at heq
  have : i = k + 1 := congrArg Fin.val
    (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hil⟩) (a₂ := ⟨k + 1, hk1⟩) heq)
  rw [List.length_take] at hi; omega

private theorem isTailWith_flatten_next {n : ℕ} {cs_full : List (List (Fin (2 * n)))}
    (hnd_full : cs_full.flatten.Nodup) (nh : List (Fin (2 * n)) → Option (Fin (2 * n))) :
    ∀ (cs : List (List (Fin (2 * n)))) (hist : List (Fin (2 * n))),
      hist ≠ [] → (hist ++ cs.flatten).Nodup → (∀ x, x ∈ hist ↔ cycleListPerm cs_full x ∈ hist) →
      (∀ c ∈ cs, c ∈ cs_full) → IsTailWith nh hist cs →
      ∀ (k : ℕ) (hk1 : k + 1 < (hist ++ cs.flatten).length), hist.length ≤ k + 1 →
        some ((hist ++ cs.flatten)[k + 1]) =
          if cycleListPerm cs_full ((hist ++ cs.flatten)[k]'(by omega)) ∉
              (hist ++ cs.flatten).take (k + 1)
          then some (cycleListPerm cs_full ((hist ++ cs.flatten)[k]'(by omega)))
          else nh ((hist ++ cs.flatten).take (k + 1))
  | [], _, _, _, _, _, _, k, hk1, _ => by simp at hk1; omega
  | c :: ds, hist, hne, hnd, hclosed, hsub, ⟨hc, hnext, htail⟩, k, hk1, hlen => by
    set σ := cycleListPerm cs_full
    have htake_hist : (hist ++ (c :: ds).flatten).take hist.length = hist := List.take_left' rfl
    have hc_in_full : c ∈ cs_full := hsub c (List.mem_cons_self ..)
    have hc_pos : 0 < c.length := List.length_pos_of_ne_nil hc
    have hflat_len : (c :: ds).flatten.length = c.length + ds.flatten.length := by
      rw [List.flatten_cons, List.length_append]
    have hlen_app : (hist ++ (c :: ds).flatten).length = hist.length + (c :: ds).flatten.length :=
      List.length_append
    by_cases h0 : k + 1 = hist.length
    · have hxk : (hist ++ (c :: ds).flatten)[k]'(by omega) ∈ hist := by
        rw [List.getElem_append_left (by omega)]; exact List.getElem_mem (by omega)
      have hσx : σ ((hist ++ (c :: ds).flatten)[k]'(by omega)) ∈
          (hist ++ (c :: ds).flatten).take (k + 1) := by
        rw [h0, htake_hist]; exact (hclosed _).mp hxk
      have hlhs : (hist ++ (c :: ds).flatten)[k + 1] = c.head hc := by
        rw [List.getElem_append_right (by omega),
          List.getElem_of_eq List.flatten_cons (by omega),
          List.getElem_append_left (by omega)]
        simp [h0, List.head_eq_getElem]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hσx h), hlhs, ← hnext]; congr 1
      rw [h0, htake_hist]
    · by_cases hc_in : k + 1 < hist.length + c.length
      · have hj : k + 1 - hist.length < c.length := by omega
        have hj0 : k - hist.length < c.length := by omega
        have hstep : (hist ++ (c :: ds).flatten)[k + 1] =
            σ ((hist ++ (c :: ds).flatten)[k]'(by omega)) := by
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_of_eq List.flatten_cons (by omega),
            List.getElem_of_eq List.flatten_cons (by omega),
            List.getElem_append_left hj, List.getElem_append_left hj0,
            cycleListPerm_next cs_full hnd_full hc_in_full (k - hist.length) hj0]
          congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hnot : σ ((hist ++ (c :: ds).flatten)[k]'(by omega)) ∉
            (hist ++ (c :: ds).flatten).take (k + 1) := by
          rw [← hstep]; exact nodup_getElem_succ_not_mem_take hnd hk1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnot h), hstep]
      · have hclosed' : ∀ x, x ∈ hist ++ c ↔ σ x ∈ hist ++ c := fun x ↦ by
          have hc_cl : ∀ y, y ∈ c ↔ σ y ∈ c := by
            rw [← permOrbitCycle_cycleListPerm hnd_full hc_in_full hc]
            exact permOrbitCycle_mem_inv _ _
          simp only [List.mem_append, hclosed x, hc_cl x]
        have hih := isTailWith_flatten_next hnd_full nh ds (hist ++ c) (by simp [hne])
          (by simpa only [List.flatten_cons, List.append_assoc] using hnd) hclosed'
          (fun e he ↦ hsub e (List.mem_cons_of_mem c he)) htail k
          (by simpa [List.flatten_cons, List.append_assoc, List.length_append] using hk1)
          (by simp only [List.length_append]; omega)
        simpa only [List.flatten_cons, List.append_assoc] using hih

theorem cos2WalkCycles_flatten_next {n : ℕ} (hn : 0 < n) {σ : Equiv.Perm (Fin (2 * n))}
    (hconn : IsConnectedPerm (canonicalPairing n) σ) :
    let l := (cos2WalkCycles n σ).flatten
    (∃ hl0 : 0 < l.length, l[0] = ⟨0, by omega⟩) ∧
    ∀ (k : ℕ) (hk1 : k + 1 < l.length),
      some l[k + 1] =
        if σ (l[k]'(by omega)) ∉ l.take (k + 1) then some (σ (l[k]'(by omega)))
        else cos2NextHead? (canonicalPairing n) (l.take (k + 1)).toFinset := by
  have hdef : cos2WalkCycles n σ = permOrbitCycle σ ⟨0, by omega⟩ ::
      buildCyclesWith σ (fun hist ↦ cos2NextHead? (canonicalPairing n) hist.toFinset)
        (permOrbitCycle σ ⟨0, by omega⟩) := by dsimp only [cos2WalkCycles]; split_ifs; rfl
  set c₀ := permOrbitCycle σ ⟨0, by omega⟩
  set nh : List (Fin (2 * n)) → Option (Fin (2 * n)) :=
    fun hist ↦ cos2NextHead? (canonicalPairing n) hist.toFinset
  set rest := buildCyclesWith σ nh c₀
  obtain ⟨hne_all, hnd_all, _, htail_r, hperm_cs⟩ :=
    buildCyclesWith_full hn σ nh (cos2NextHead?_valid_of_connected hconn)
  have hc₀_ne := permOrbitCycle_ne_nil σ ⟨0, by omega⟩
  have hlen0 : 0 < c₀.length := List.length_pos_of_ne_nil hc₀_ne
  have hflat : (cos2WalkCycles n σ).flatten = c₀ ++ rest.flatten := by rw [hdef, List.flatten_cons]
  have hnd : (c₀ ++ rest.flatten).Nodup := List.flatten_cons ▸ hnd_all
  refine ⟨⟨by rw [hflat, List.length_append]; omega, ?_⟩, fun k hk1 ↦ ?_⟩
  · rw [List.getElem_of_eq hflat (by rw [hflat, List.length_append]; omega),
      List.getElem_append_left hlen0, ← List.head_eq_getElem (h := hc₀_ne), permOrbitCycle_head]
  · have hk1' : k + 1 < (c₀ ++ rest.flatten).length := hflat ▸ hk1
    have hl_eq : ∀ {j} (hj : j < (cos2WalkCycles n σ).flatten.length),
        (cos2WalkCycles n σ).flatten[j] = (c₀ ++ rest.flatten)[j]'(hflat ▸ hj) := fun hj ↦
      List.getElem_of_eq hflat hj
    have htake : (cos2WalkCycles n σ).flatten.take (k + 1) = (c₀ ++ rest.flatten).take (k + 1) := by
      rw [hflat]
    by_cases hkc0 : k + 1 < c₀.length
    · have hnxt := cycleListPerm_next (c₀ :: rest) hnd_all (List.mem_cons_self ..) k (by omega)
      have hpermeq : cycleListPerm (c₀ :: rest) = σ := hperm_cs
      rw [hpermeq] at hnxt; simp only [Nat.mod_eq_of_lt hkc0] at hnxt
      have hstep : (c₀ ++ rest.flatten)[k + 1] = σ ((c₀ ++ rest.flatten)[k]'(by omega)) := by
        rw [List.getElem_append_left hkc0, List.getElem_append_left (by omega), hnxt]
      have hnot : σ ((c₀ ++ rest.flatten)[k]'(by omega)) ∉ (c₀ ++ rest.flatten).take (k + 1) := by
        rw [← hstep]; exact nodup_getElem_succ_not_mem_take hnd hk1'
      rw [hl_eq hk1, hl_eq (by omega), htake, ite_eq_left_iff.mpr (fun h ↦ absurd hnot h), hstep]
    · have hres := isTailWith_flatten_next hnd_all nh rest c₀ hc₀_ne hnd
        (fun x ↦ by simpa only [hperm_cs] using permOrbitCycle_mem_inv σ ⟨0, by omega⟩ x)
        (fun e he ↦ List.mem_cons_of_mem c₀ he) htail_r k hk1' (by omega)
      rw [hperm_cs] at hres; rw [← hl_eq hk1, ← hl_eq (by omega), ← htake] at hres; exact hres

lemma list_take_succ_eq_append {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  refine List.ext_getElem (by
      rw [List.length_append, List.length_take, List.length_take, List.length_singleton]; omega)
    fun i hi1 hi2 ↦ ?_
  rw [List.length_take] at hi1
  by_cases hik : i < k
  · rw [List.getElem_take, List.getElem_append_left (by rw [List.length_take]; omega),
      List.getElem_take]
  · have hie : i = k := by omega
    subst hie; rw [List.getElem_take, List.getElem_append_right (by simp)]; simp

theorem lockstep_prefix {n : ℕ} (hn : 0 < n) {σ₁ σ₂ : Equiv.Perm (Fin (2 * n))}
    (hconn₁ : IsConnectedPerm (canonicalPairing n) σ₁)
    (hconn₂ : IsConnectedPerm (canonicalPairing n) σ₂) (φ : Equiv.Perm (Fin (2 * n)))
    (hbar : ∀ x, φ ((canonicalPairing n).bar x) = (canonicalPairing n).bar (φ x))
    (hφ0 : φ ⟨0, by omega⟩ = ⟨0, by omega⟩) (hconj : σ₂ = φ * σ₁ * φ⁻¹)
    (hstep_fix : ∀ (k : ℕ) (_hk1 : k + 1 < 2 * n)
      (hk₁ : k + 1 < (cos2WalkCycles n σ₁).flatten.length)
      (hk₂ : k + 1 < (cos2WalkCycles n σ₂).flatten.length),
      (cos2WalkCycles n σ₁).flatten.take (k + 1) = (cos2WalkCycles n σ₂).flatten.take (k + 1) →
      (∀ x ∈ (cos2WalkCycles n σ₁).flatten.take (k + 1), φ x = x) →
      (cos2WalkCycles n σ₂).flatten[k + 1] = φ ((cos2WalkCycles n σ₁).flatten[k + 1]) →
      (cos2WalkCycles n σ₁).flatten[k + 1] ∉ (cos2WalkCycles n σ₁).flatten.take (k + 1) →
      (cos2WalkCycles n σ₂).flatten[k + 1] ∉ (cos2WalkCycles n σ₂).flatten.take (k + 1) →
      φ ((cos2WalkCycles n σ₁).flatten[k + 1]) = (cos2WalkCycles n σ₁).flatten[k + 1]) :
    φ = 1 := by
  set l₁ := (cos2WalkCycles n σ₁).flatten; set l₂ := (cos2WalkCycles n σ₂).flatten
  obtain ⟨hcan₁, huniv₁, _⟩ := cos2WalkCycles_spec hn hconn₁
  obtain ⟨hcan₂, huniv₂, _⟩ := cos2WalkCycles_spec hn hconn₂
  have hlen : ∀ l : List (Fin (2 * n)), l.Nodup → (∀ x, x ∈ l) → l.length = 2 * n :=
    fun l hnd hu ↦ by
      rw [← List.toFinset_card_of_nodup hnd,
        Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (hu x),
        Finset.card_univ, Fintype.card_fin]
  have hlen₁ := hlen l₁ hcan₁.nodup_flatten huniv₁
  have hlen₂ := hlen l₂ hcan₂.nodup_flatten huniv₂
  obtain ⟨⟨hl0₁, hl0_eq₁⟩, hnext₁⟩ := cos2WalkCycles_flatten_next hn hconn₁
  obtain ⟨⟨hl0₂, hl0_eq₂⟩, hnext₂⟩ := cos2WalkCycles_flatten_next hn hconn₂
  have hpref : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * n → l₁.take m = l₂.take m ∧ ∀ x ∈ l₁.take m, φ x = x := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm1 hmle; rcases Nat.eq_or_lt_of_le hm1 with h1 | hmgt
      · have hm0 : m = 0 := by omega
        subst hm0; rw [list_take_succ_eq_append l₁ hl0₁, list_take_succ_eq_append l₂ hl0₂]
        dsimp only [l₁, l₂]; simp [hl0_eq₁, hl0_eq₂, hφ0]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        obtain ⟨ih_eq, ih_fix⟩ := ih (by omega) (by omega)
        have hk1 : k + 1 < 2 * n := by omega
        have hk₁ : k + 1 < l₁.length := by omega
        have hk₂ : k + 1 < l₂.length := by omega
        have hx₁_mem : l₁[k]'(by omega) ∈ l₁.take (k + 1) :=
          List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega, List.getElem_take⟩
        have hxk_eq : l₂[k]'(by omega) = l₁[k]'(by omega) := by
          have hget₁ : (l₁.take (k + 1))[k]'(by simp; omega) = l₁[k] := List.getElem_take
          have hget₂ : (l₂.take (k + 1))[k]'(by simp; omega) = l₂[k] := List.getElem_take
          rw [← hget₂, ← hget₁]; congr 1; exact ih_eq.symm
        have hσx : σ₂ (l₂[k]'(by omega)) = φ (σ₁ (l₁[k]'(by omega))) := by
          have hφinv : φ⁻¹ (l₁[k]'(by omega)) = l₁[k]'(by omega) :=
            Equiv.Perm.inv_eq_iff_eq.mpr (ih_fix _ hx₁_mem).symm
          rw [hxk_eq]; simp only [hconj, Equiv.Perm.coe_mul, Function.comp_apply, hφinv]
        have hn₁ := hnext₁ k hk₁; have hn₂ := hnext₂ k hk₂; rw [hσx, ← ih_eq] at hn₂
        have hv_eq : l₂[k + 1] = l₁[k + 1] ∧ φ l₁[k + 1] = l₁[k + 1] := by
          by_cases hmem : σ₁ (l₁[k]'(by omega)) ∈ l₁.take (k + 1)
          · have hmem₂ : φ (σ₁ (l₁[k]'(by omega))) ∈ l₁.take (k + 1) := by rwa [ih_fix _ hmem]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd hmem h)] at hn₁
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd hmem₂ h)] at hn₂
            exact ⟨(Option.some.inj (hn₁.trans hn₂.symm)).symm, (canonicalPairing n).bar_injective
              (by rw [← hbar, ih_fix _ (List.mem_toFinset.mp (cos2NextHead?_bar_mem hn₁.symm))])⟩
          · have hmem₂ : φ (σ₁ (l₁[k]'(by omega))) ∉ l₁.take (k + 1) := fun h ↦
              hmem ((φ.injective (ih_fix _ h).symm) ▸ h)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at hn₁
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem₂ h)] at hn₂
            have hv₁ : l₁[k + 1] = σ₁ (l₁[k]'(by omega)) := Option.some.inj hn₁
            have hv₂ : l₂[k + 1] = φ l₁[k + 1] :=
              Option.some.inj (hn₂.trans (congrArg (some ∘ φ) hv₁.symm))
            have hfix := hstep_fix k hk1 hk₁ hk₂ ih_eq ih_fix hv₂
              (nodup_getElem_succ_not_mem_take hcan₁.nodup_flatten hk₁)
              (nodup_getElem_succ_not_mem_take hcan₂.nodup_flatten hk₂)
            exact ⟨hv₂.trans hfix, hfix⟩
        rw [list_take_succ_eq_append l₁ hk₁, list_take_succ_eq_append l₂ hk₂, ih_eq, hv_eq.1]
        refine ⟨rfl, fun x hx ↦ ?_⟩; rw [← ih_eq, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (ih_fix x) (fun h ↦ h ▸ hv_eq.1 ▸ hv_eq.2)
  have htake_univ : l₁.take (2 * n) = l₁ := List.take_of_length_le (by omega)
  exact Equiv.ext fun x ↦ (hpref (2 * n) (by omega) le_rfl).2 x
    (by rw [htake_univ]; exact huniv₁ x)

end

end Papers.arxiv_2309_13774
