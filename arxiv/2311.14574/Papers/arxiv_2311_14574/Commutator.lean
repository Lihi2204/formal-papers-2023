module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bonatto, "Two Galois connections for
   left quasigroups", arXiv:2311.14574, https://arxiv.org/abs/2311.14574. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14574.Cayley
public import PaperLib.Algebra.Universal.Modularity.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Commutator Theory and Central Extensions of Left Quasigroups

Formalization of Section 3.1 (`Commutator theory and central extensions`) of Marco Bonatto's
*Two Galois connections for left quasigroups* (`arXiv:2311.14574`, `Galois_3.tex:1026-1206`).

## Main declarations

- `Centralizes`, `centralizes_iff_term`, `commutator`, `IsAbelianCon`, `IsCentralCon`,
  `centerCon`, `IsAbelianLQ`, `upperCenter`, `IsNilpotentOfLength`, `IsNilpotent`:
  term-condition centralization $C(\alpha, \beta; \delta)$, commutators $[\alpha, \beta]$, the
  center $\zeta_Q$, upper central series $\zeta_n(Q)$, abelianness, nilpotency, and
  quotient reduction $Q / \zeta_Q$.
- `centralizes_disRel_comm`, `centralizes_stabilizer_eq`,
  `disRel_central_in_dis_of_le_centerCon`, `disPointStabilizer_eq_of_le_centerCon`:
  commutation of relative displacement groups and equality of point stabilizers
  (Lemma `\ref{from CP}` and Corollary `\ref{corollary from CP}`).
- `CentralExt`, `CentralExt.proj₁`, `CentralExt.subsingletonEquivAffineLQ`,
  `punitEquivAffineLQ`, `CentralExt.isIdempotent_iff`, `term_realize_centralExt`,
  `isCentralCon_ker_proj₁`, `conj_zpow_leftMulGen_mul_inv`, `disRel_ker_proj₁_action`,
  `CentralExt.fiberCon`, `CentralExt.isConnected_fiber_of_orbitCongruence_disRel_eq`,
  `CentralExt.isConnected_fiber_of_orbitCongruence_disRel_fiberCon_eq`:
  central extensions $\mathrm{Aff}(Q, A, g, f, \theta)$, term representations, centrality of
  $\ker p_1$, conjugate action formulas, fiber congruences $\alpha_N$, and connectedness of
  fibers.

## Source correspondence

- `Galois_3.tex:1032-1049`: `Centralizes`, `centralizes_iff_term`, `commutator`, `IsAbelianCon`,
  `IsCentralCon`, `centerCon`, `IsAbelianLQ`, `upperCenter`, `IsNilpotentOfLength`,
  `IsNilpotent`, `isNilpotentOfLength_quot_centerCon`, `IsNilpotent.quot_centerCon`.
- `Galois_3.tex:1071-1077`:
  `centralizes_disRel_comm`, `centralizes_stabilizer_eq`,
  `disRel_central_in_dis_of_le_centerCon`, `disPointStabilizer_eq_of_le_centerCon`.
- `Galois_3.tex:1088-1156`: `CentralExt`, `CentralExt.proj₁`,
  `punitEquivAffineLQ`, `CentralExt.isIdempotent_iff`, `term_realize_centralExt`,
  `isCentralCon_ker_proj₁`, `conj_zpow_leftMulGen_mul_inv`, `disRel_ker_proj₁_action`.
- `Galois_3.tex:1158-1206`: `CentralExt.fiberCon`,
  `CentralExt.isConnected_fiber_of_orbitCongruence_disRel_eq`,
  `CentralExt.isConnected_fiber_of_orbitCongruence_disRel_fiberCon_eq`.
-/

public section

universe u v

namespace Papers.arxiv_2311_14574

open FirstOrder FirstOrder.Language

/-! ### Commutators, Center, Upper Central Series, and Nilpotency -/

section CommutatorAndCenter

private lemma isPolyOp_term_realize {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {n : ℕ} (t : L.Term (Fin (n + 1))) :
    IsPolyOp L (fun (a : M) (w : Fin n → M) ↦ t.realize (Fin.cons a w)) := by
  induction t with
  | var k =>
    induction k using Fin.cases with
    | zero => exact .fst
    | succ i => exact .proj i
  | func f _ ih => exact IsPolyOp.funMap f ih

private lemma isPolyOp_exists_fintype_term {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {n : ℕ} {s : M → (Fin n → M) → M} (hs : IsPolyOp L s) :
    ∃ (σ : Type) (_ : Fintype σ) (t : L.Term (Unit ⊕ (Fin n ⊕ σ))) (c : σ → M),
      ∀ (a : M) (w : Fin n → M), s a w = t.realize (Sum.elim (fun _ ↦ a) (Sum.elim w c)) := by
  induction hs with
  | fst => exact ⟨Empty, inferInstance, .var (.inl ()), Empty.elim, fun _ _ ↦ rfl⟩
  | proj i => exact ⟨Empty, inferInstance, .var (.inr (.inl i)), Empty.elim, fun _ _ ↦ rfl⟩
  | const m => exact ⟨Unit, inferInstance, .var (.inr (.inr ())), fun _ ↦ m, fun _ _ ↦ rfl⟩
  | @funMap r f _ _ ih =>
    choose σ instF t c hc using ih
    refine ⟨Σ j : Fin r, σ j, inferInstance,
      .func f (fun j ↦ (t j).relabel (Sum.map id (Sum.map id fun s ↦ ⟨j, s⟩))),
      fun p ↦ c p.1 p.2, fun a w ↦ ?_⟩
    rw [Term.realize_func]
    refine congrArg (Structure.funMap f) (funext fun j ↦ ?_)
    rw [Term.realize_relabel, hc j a w]
    refine congrArg (t j).realize (funext fun u ↦ ?_)
    rcases u with _ | (i | s) <;> rfl

private lemma isPolyOp_exists_fin_term {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {n : ℕ} {s : M → (Fin n → M) → M} (hs : IsPolyOp L s) :
    ∃ (k : ℕ) (t : L.Term (Fin ((n + k) + 1))) (c : Fin k → M),
      ∀ (a : M) (w : Fin n → M), s a w = t.realize (Fin.cons a (Fin.addCases w c)) := by
  obtain ⟨σ, _, t, c, hc⟩ := isPolyOp_exists_fintype_term hs
  let k := Fintype.card σ
  let e := Fintype.equivFin σ
  let φ : Unit ⊕ (Fin n ⊕ σ) → Fin ((n + k) + 1) :=
    Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun i ↦ (Fin.castAdd k i).succ) (fun s ↦ (Fin.natAdd n (e s)).succ))
  refine ⟨k, t.relabel φ, fun j ↦ c (e.symm j), fun a w ↦ ?_⟩
  rw [hc a w, Term.realize_relabel]
  refine congrArg t.realize (funext fun u ↦ ?_)
  rcases u with _ | (i | s)
  · rfl
  · simp [φ, Fin.cons_succ]
  · simp [φ, Fin.cons_succ]

/-- Centralization relation $C(\alpha, \beta; \delta)$ on a left quasigroup `Q`
(`Galois_3.tex:1032-1033`). -/
@[expose] def Centralizes {Q : Type*} [LeftQuasigroup Q] (α β δ : Con Q) : Prop :=
  CentralizesMod leftQuasigroupLanguage α.toSetoid β.toSetoid δ.toSetoid

theorem centralizes_def {Q : Type*} [LeftQuasigroup Q] (α β δ : Con Q) :
    Centralizes α β δ =
      CentralizesMod leftQuasigroupLanguage α.toSetoid β.toSetoid δ.toSetoid := rfl

@[simp, grind =]
theorem centralizes_iff {Q : Type*} [LeftQuasigroup Q] {α β δ : Con Q} :
    Centralizes α β δ ↔
      CentralizesMod leftQuasigroupLanguage α.toSetoid β.toSetoid δ.toSetoid := Iff.rfl

/-- Characterization of `Centralizes α β δ` via the $(n + 1)$-ary term condition
(`Galois_3.tex:1032-1033`). -/
theorem centralizes_iff_term {Q : Type*} [LeftQuasigroup Q] {α β δ : Con Q} :
    Centralizes α β δ ↔
      ∀ (n : ℕ) (t : leftQuasigroupLanguage.Term (Fin (n + 1))) (x y : Q) (z u : Fin n → Q),
        α x y → (∀ i, β (z i) (u i)) →
          δ (t.realize (Fin.cons x z)) (t.realize (Fin.cons x u)) →
          δ (t.realize (Fin.cons y z)) (t.realize (Fin.cons y u)) := by
  refine ⟨fun h n t x y z u hxy hzu ht ↦ ?_, fun h n s hs x y hxy z u hzu hsx ↦ ?_⟩
  · exact h n (fun a w ↦ t.realize (Fin.cons a w)) (isPolyOp_term_realize t) hxy hzu ht
  · obtain ⟨k, t, c, ht⟩ := isPolyOp_exists_fin_term hs
    change δ (s x z) (s x u) at hsx
    change δ (s y z) (s y u)
    have h1 : δ (t.realize (Fin.cons x (Fin.addCases z c)))
        (t.realize (Fin.cons x (Fin.addCases u c))) := by
      simpa only [← ht] using hsx
    have hpad : ∀ i : Fin (n + k), β (Fin.addCases z c i) (Fin.addCases u c i) := by
      intro i
      induction i using Fin.addCases with
      | left j => simpa using hzu j
      | right j => simpa using β.refl (c j)
    have h2 := h (n + k) t x y (Fin.addCases z c) (Fin.addCases u c) hxy hpad h1
    simpa only [← ht] using h2

/-- Congruence commutator $[\alpha, \beta]$ (`Galois_3.tex:1040`). -/
@[expose] def commutator {Q : Type*} [LeftQuasigroup Q] (α β : Con Q) : Con Q :=
  Congruence.commutator α β

theorem commutator_def {Q : Type*} [LeftQuasigroup Q] (α β : Con Q) :
    commutator α β = Congruence.commutator α β := rfl

section CommutatorProps
variable {Q : Type*} [LeftQuasigroup Q]

theorem commutator_le_left (α β : Con Q) : commutator α β ≤ α :=
  Congruence.commutator_le_left α β

theorem commutator_le_right (α β : Con Q) : commutator α β ≤ β :=
  Congruence.commutator_le_right α β

theorem commutator_le_inf (α β : Con Q) : commutator α β ≤ α ⊓ β :=
  Congruence.commutator_le_inf α β

theorem centralizes_commutator (α β : Con Q) : Centralizes α β (commutator α β) :=
  Congruence.centralizesMod_commutator α β

theorem commutator_le_of_centralizes {α β δ : Con Q} (h : Centralizes α β δ) :
    commutator α β ≤ δ :=
  Congruence.commutator_le_of_centralizesMod h

theorem isLeast_commutator (α β : Con Q) :
    IsLeast {δ : Con Q | Centralizes α β δ} (commutator α β) :=
  Congruence.isLeast_commutator α β

@[grind =]
theorem commutator_eq_bot_iff {α β : Con Q} :
    commutator α β = ⊥ ↔ Centralizes α β ⊥ :=
  Congruence.commutator_eq_bot_iff

theorem commutator_mono {α₁ α₂ β₁ β₂ : Con Q} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    commutator α₁ β₁ ≤ commutator α₂ β₂ :=
  Congruence.commutator_mono hα hβ

/-- A congruence $\alpha \in \mathrm{Con}(Q)$ is abelian if $C(\alpha, \alpha; 0_Q)$
(`Galois_3.tex:1044`). -/
@[expose] def IsAbelianCon (α : Con Q) : Prop :=
  Centralizes α α ⊥

theorem isAbelianCon_def (α : Con Q) : IsAbelianCon α = Centralizes α α ⊥ := rfl

@[simp, grind =]
theorem isAbelianCon_iff {α : Con Q} : IsAbelianCon α ↔ Centralizes α α ⊥ := Iff.rfl

theorem isAbelianCon_iff_commutator_eq_bot {α : Con Q} :
    IsAbelianCon α ↔ commutator α α = ⊥ :=
  commutator_eq_bot_iff.symm

/-- A congruence $\alpha \in \mathrm{Con}(Q)$ is central if $C(\alpha, 1_Q; 0_Q)$
(`Galois_3.tex:1045`). -/
@[expose] def IsCentralCon (α : Con Q) : Prop :=
  Centralizes α ⊤ ⊥

theorem isCentralCon_def (α : Con Q) : IsCentralCon α = Centralizes α ⊤ ⊥ := rfl

@[simp, grind =]
theorem isCentralCon_iff {α : Con Q} : IsCentralCon α ↔ Centralizes α ⊤ ⊥ := Iff.rfl

theorem isCentralCon_iff_commutator_eq_bot {α : Con Q} :
    IsCentralCon α ↔ commutator α ⊤ = ⊥ :=
  commutator_eq_bot_iff.symm

theorem IsCentralCon.isAbelianCon {α : Con Q} (h : IsCentralCon α) : IsAbelianCon α :=
  CentralizesMod.anti_right (fun _ _ _ ↦ trivial) h

theorem IsCentralCon.of_le {α β : Con Q} (hab : α ≤ β) (hβ : IsCentralCon β) : IsCentralCon α :=
  CentralizesMod.anti_left (fun _ _ h ↦ hab h) hβ

theorem IsAbelianCon.of_le {α β : Con Q} (hab : α ≤ β) (hβ : IsAbelianCon β) : IsAbelianCon α :=
  (CentralizesMod.anti_left (fun _ _ h ↦ hab h) hβ).anti_right (fun _ _ h ↦ hab h)

theorem isCentralCon_bot : IsCentralCon (⊥ : Con Q) :=
  centralizesMod_of_le_left (fun _ _ h ↦ h) _

theorem isAbelianCon_bot : IsAbelianCon (⊥ : Con Q) :=
  isCentralCon_bot.isAbelianCon

end CommutatorProps

/-- The center $\zeta_Q$ is the largest central congruence of `Q` (`Galois_3.tex:1047`). -/
@[expose] def centerCon (Q : Type*) [LeftQuasigroup Q] : Con Q :=
  sSup {α : Con Q | IsCentralCon α}

theorem centerCon_def (Q : Type*) [LeftQuasigroup Q] :
    centerCon Q = sSup {α : Con Q | IsCentralCon α} := rfl

theorem isCentralCon_centerCon (Q : Type*) [LeftQuasigroup Q] : IsCentralCon (centerCon Q) := by
  rw [centerCon_def, sSup_eq_iSup']
  exact centralizesMod_iSup_left_iff.mpr fun p ↦ p.2

theorem le_centerCon_iff {Q : Type*} [LeftQuasigroup Q] {α : Con Q} :
    α ≤ centerCon Q ↔ IsCentralCon α :=
  ⟨fun h ↦ (isCentralCon_centerCon Q).of_le h, fun h ↦ le_sSup h⟩

theorem isGreatest_centerCon (Q : Type*) [LeftQuasigroup Q] :
    IsGreatest {α : Con Q | IsCentralCon α} (centerCon Q) :=
  ⟨isCentralCon_centerCon Q, fun _ h ↦ le_centerCon_iff.mpr h⟩

/-- A left quasigroup `Q` is abelian if $\zeta_Q = 1_Q$ (`Galois_3.tex:1047`). -/
@[expose] def IsAbelianLQ (Q : Type*) [LeftQuasigroup Q] : Prop :=
  centerCon Q = ⊤

theorem isAbelianLQ_def (Q : Type*) [LeftQuasigroup Q] :
    IsAbelianLQ Q = (centerCon Q = ⊤) := rfl

@[simp, grind =]
theorem isAbelianLQ_iff {Q : Type*} [LeftQuasigroup Q] :
    IsAbelianLQ Q ↔ centerCon Q = ⊤ := Iff.rfl

theorem isAbelianLQ_iff_isAbelianStructure (Q : Type*) [LeftQuasigroup Q] :
    IsAbelianLQ Q ↔ IsAbelianStructure leftQuasigroupLanguage Q := by
  rw [isAbelianLQ_iff, ← top_le_iff, le_centerCon_iff, isCentralCon_iff_commutator_eq_bot,
    commutator_def, isAbelianStructure_iff]

/-- Converts a magma isomorphism `e : Q₁ ≃* Q₂` between left quasigroups into a
`leftQuasigroupLanguage`-isomorphism. -/
@[expose] def mulEquivToLang {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) : Q₁ ≃[leftQuasigroupLanguage] Q₂ where
  toEquiv := e.toEquiv
  map_fun' {n} op x := match n, op with
    | 2, .mul => e.map_mul (x 0) (x 1)
    | 2, .ldiv => MulHom.map_ldiv e.toMulHom (x 0) (x 1)
  map_rel' {_} r := isEmptyElim r

@[simp, grind =]
theorem mulEquivToLang_apply {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) (x : Q₁) : mulEquivToLang e x = e x := rfl

@[simp, grind =]
theorem mulEquivToLang_symm_apply {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) (y : Q₂) : (mulEquivToLang e).symm y = e.symm y := rfl

private lemma fin_comp_cons {α β : Type*} {n : ℕ} (f : α → β) (a : α) (z : Fin n → α) :
    f ∘ Fin.cons a z = Fin.cons (f a) (f ∘ z) := by
  ext i; induction i using Fin.cases <;> rfl

private theorem centralizes_of_mulEquiv_forward {Q₁ Q₂ : Type*}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) {α β δ : Con Q₁}
    (h : Centralizes α β δ) :
    Centralizes ((mulEquivToLang e).congruenceOrderIso α)
      ((mulEquivToLang e).congruenceOrderIso β)
      ((mulEquivToLang e).congruenceOrderIso δ) := by
  rw [centralizes_iff_term] at h ⊢
  intro n t x y z u hxy hzu htx
  simp only [Equiv.congruenceOrderIso_apply_rel, mulEquivToLang_symm_apply] at hxy hzu htx ⊢
  have hreal : ∀ (a : Q₂) (w : Fin n → Q₂),
      e.symm (t.realize (Fin.cons a w)) = t.realize (Fin.cons (e.symm a) (e.symm ∘ w)) := by
    intro a w
    rw [← fin_comp_cons]
    exact (HomClass.realize_term (mulEquivToLang e).symm).symm
  rw [hreal x z, hreal x u] at htx
  rw [hreal y z, hreal y u]
  exact h n t (e.symm x) (e.symm y) (e.symm ∘ z) (e.symm ∘ u) hxy hzu htx

theorem centralizes_of_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) {α β δ : Con Q₁} :
    Centralizes ((mulEquivToLang e).congruenceOrderIso α)
      ((mulEquivToLang e).congruenceOrderIso β)
      ((mulEquivToLang e).congruenceOrderIso δ) ↔ Centralizes α β δ := by
  refine ⟨fun h ↦ ?_, centralizes_of_mulEquiv_forward e⟩
  have h' := centralizes_of_mulEquiv_forward e.symm h
  have hiso : ∀ η : Con Q₁,
      (mulEquivToLang e.symm).congruenceOrderIso ((mulEquivToLang e).congruenceOrderIso η) = η :=
    fun η ↦ by ext a b; simp
  simpa only [hiso] using h'

theorem isCentralCon_of_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) {α : Con Q₁} :
    IsCentralCon ((mulEquivToLang e).congruenceOrderIso α) ↔ IsCentralCon α := by
  simp only [IsCentralCon]
  rw [← OrderIso.map_top (mulEquivToLang e).congruenceOrderIso,
    ← OrderIso.map_bot (mulEquivToLang e).congruenceOrderIso]
  exact centralizes_of_mulEquiv e

theorem centerCon_map_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) :
    (mulEquivToLang e).congruenceOrderIso (centerCon Q₁) = centerCon Q₂ := by
  refine le_antisymm ?_ ?_
  · rw [le_centerCon_iff, isCentralCon_of_mulEquiv]; exact isCentralCon_centerCon Q₁
  · rw [← (mulEquivToLang e).congruenceOrderIso.apply_symm_apply (centerCon Q₂)]
    apply (mulEquivToLang e).congruenceOrderIso.monotone
    rw [le_centerCon_iff, ← isCentralCon_of_mulEquiv e, OrderIso.apply_symm_apply]
    exact isCentralCon_centerCon Q₂

theorem centerCon_rel_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) {x y : Q₁} : centerCon Q₂ (e x) (e y) ↔ centerCon Q₁ x y := by
  rw [← centerCon_map_mulEquiv e, Equiv.congruenceOrderIso_apply_rel]
  simp [mulEquivToLang_symm_apply]

theorem isAbelianLQ_of_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) : IsAbelianLQ Q₁ ↔ IsAbelianLQ Q₂ := by
  simp only [isAbelianLQ_iff, ← centerCon_map_mulEquiv e]
  rw [← (mulEquivToLang e).congruenceOrderIso.map_top,
    (mulEquivToLang e).congruenceOrderIso.injective.eq_iff]

/-- Upper central series $\zeta_n(Q)$ of a left quasigroup `Q`: $\zeta_0(Q) = 0_Q$ and
$\zeta_{n+1}(Q) / \zeta_n(Q) = \zeta_{Q / \zeta_n(Q)}$ (`Galois_3.tex:1048`). -/
@[expose] def upperCenter (Q : Type*) [LeftQuasigroup Q] : ℕ → Con Q
  | 0 => ⊥
  | n + 1 =>
    ((conCorrespondence (upperCenter Q n)).symm (centerCon (Quot (upperCenter Q n)))).1

@[simp]
theorem upperCenter_zero (Q : Type*) [LeftQuasigroup Q] : upperCenter Q 0 = ⊥ := rfl

theorem upperCenter_succ (Q : Type*) [LeftQuasigroup Q] (n : ℕ) :
    upperCenter Q (n + 1) =
      ((conCorrespondence (upperCenter Q n)).symm (centerCon (Quot (upperCenter Q n)))).1 := rfl

theorem upperCenter_le_succ (Q : Type*) [LeftQuasigroup Q] (n : ℕ) :
    upperCenter Q n ≤ upperCenter Q (n + 1) :=
  ((conCorrespondence (upperCenter Q n)).symm (centerCon (Quot (upperCenter Q n)))).2

theorem upperCenter_mono (Q : Type*) [LeftQuasigroup Q] : Monotone (upperCenter Q) :=
  monotone_nat_of_le_succ (upperCenter_le_succ Q)

theorem quotCon_upperCenter_succ (Q : Type*) [LeftQuasigroup Q] (n : ℕ) :
    quotCon (upperCenter_le_succ Q n) = centerCon (Quot (upperCenter Q n)) :=
  (conCorrespondence (upperCenter Q n)).apply_symm_apply (centerCon (Quot (upperCenter Q n)))

private noncomputable def quotEquivOfRel {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁]
    [LeftQuasigroup Q₂] {α₁ : Con Q₁} {α₂ : Con Q₂} (f : Q₁ →ₙ* Q₂)
    (hf : Function.Surjective f) (hrel : ∀ x y : Q₁, α₁ x y ↔ α₂ (f x) (f y)) :
    Quot α₁ ≃* Quot α₂ :=
  MulEquiv.ofBijective
    (quotLift α₁ ((quotMk α₂).comp f) fun _ _ h ↦ quotMk_eq_iff.mpr ((hrel _ _).mp h))
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using quotInduction with | h x =>
      induction q₂ using quotInduction with | h y =>
      exact quotMk_eq_iff.mpr ((hrel x y).mpr (quotMk_eq_iff.mp h)),
     fun q ↦ by
      induction q using quotInduction with | h y =>
      obtain ⟨x, rfl⟩ := hf y; exact ⟨quotMk α₁ x, rfl⟩⟩

/-- Canonical isomorphism `Quot (⊥ : Con Q) ≃* Q`. -/
@[expose] noncomputable def quotBotEquiv (Q : Type*) [LeftQuasigroup Q] : Quot (⊥ : Con Q) ≃* Q :=
  MulEquiv.ofBijective (quotLift ⊥ (MulHom.id Q) le_rfl)
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using quotInduction with | h x =>
      induction q₂ using quotInduction with | h y => exact quotMk_eq_iff.mpr h,
     fun x ↦ ⟨quotMk ⊥ x, rfl⟩⟩

@[simp, grind =]
theorem quotBotEquiv_quotMk {Q : Type*} [LeftQuasigroup Q] (x : Q) :
    quotBotEquiv Q (quotMk ⊥ x) = x := rfl

@[simp]
theorem upperCenter_one (Q : Type*) [LeftQuasigroup Q] : upperCenter Q 1 = centerCon Q := by
  ext x y
  rw [upperCenter_succ, upperCenter_zero, conCorrespondence_symm_apply_coe, Congruence.comap_rel]
  change centerCon (Quot (⊥ : Con Q)) (quotMk ⊥ x) (quotMk ⊥ y) ↔ _
  rw [← centerCon_rel_mulEquiv (quotBotEquiv Q), quotBotEquiv_quotMk, quotBotEquiv_quotMk]

theorem upperCenter_one_le (Q : Type*) [LeftQuasigroup Q] (k : ℕ) :
    centerCon Q ≤ upperCenter Q (k + 1) :=
  upperCenter_one Q ▸ upperCenter_mono Q (Nat.le_add_left 1 k)

theorem upperCenter_map_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) (n : ℕ) :
    (mulEquivToLang e).congruenceOrderIso (upperCenter Q₁ n) = upperCenter Q₂ n := by
  induction n with
  | zero => exact OrderIso.map_bot _
  | succ n ih =>
    let qIso : Quot (upperCenter Q₁ n) ≃* Quot (upperCenter Q₂ n) :=
      quotEquivOfRel e.toMulHom e.surjective fun a b ↦ by
        simp [← ih, Equiv.congruenceOrderIso_apply_rel, mulEquivToLang_symm_apply]
    ext x y; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
    simp only [Equiv.congruenceOrderIso_apply_rel, mulEquivToLang_symm_apply, e.symm_apply_apply]
    change upperCenter Q₁ (n + 1) a b ↔ upperCenter Q₂ (n + 1) (e a) (e b)
    simp only [upperCenter_succ, conCorrespondence_symm_apply_coe, Congruence.comap_rel]
    exact (centerCon_rel_mulEquiv qIso).symm

/-- `Q` is nilpotent of length `n` if $\zeta_n(Q) = 1_Q$ (`Galois_3.tex:1049`). -/
@[expose] def IsNilpotentOfLength (Q : Type*) [LeftQuasigroup Q] (n : ℕ) : Prop :=
  upperCenter Q n = ⊤

theorem isNilpotentOfLength_def (Q : Type*) [LeftQuasigroup Q] (n : ℕ) :
    IsNilpotentOfLength Q n = (upperCenter Q n = ⊤) := rfl

@[simp, grind =]
theorem isNilpotentOfLength_iff {Q : Type*} [LeftQuasigroup Q] {n : ℕ} :
    IsNilpotentOfLength Q n ↔ upperCenter Q n = ⊤ := Iff.rfl

/-- `Q` is nilpotent if it is nilpotent of some finite length `n` (`Galois_3.tex:1049`). -/
@[expose] def IsNilpotent (Q : Type*) [LeftQuasigroup Q] : Prop :=
  ∃ n : ℕ, IsNilpotentOfLength Q n

theorem isNilpotent_def (Q : Type*) [LeftQuasigroup Q] :
    IsNilpotent Q = ∃ n : ℕ, IsNilpotentOfLength Q n := rfl

@[simp, grind =]
theorem isNilpotent_iff {Q : Type*} [LeftQuasigroup Q] :
    IsNilpotent Q ↔ ∃ n : ℕ, IsNilpotentOfLength Q n := Iff.rfl

theorem isNilpotentOfLength_zero_iff_subsingleton (Q : Type*) [LeftQuasigroup Q] :
    IsNilpotentOfLength Q 0 ↔ Subsingleton Q := by
  rw [isNilpotentOfLength_iff, upperCenter_zero, Congruence.bot_eq_top_iff]

theorem isNilpotentOfLength_one_iff_isAbelianLQ (Q : Type*) [LeftQuasigroup Q] :
    IsNilpotentOfLength Q 1 ↔ IsAbelianLQ Q := by
  rw [isNilpotentOfLength_iff, upperCenter_one, isAbelianLQ_iff]

theorem IsAbelianLQ.isNilpotent {Q : Type*} [LeftQuasigroup Q] (h : IsAbelianLQ Q) :
    IsNilpotent Q :=
  ⟨1, (isNilpotentOfLength_one_iff_isAbelianLQ Q).mpr h⟩

theorem IsNilpotentOfLength.mono {Q : Type*} [LeftQuasigroup Q] {m n : ℕ} (hmn : m ≤ n)
    (hm : IsNilpotentOfLength Q m) : IsNilpotentOfLength Q n := by
  rw [isNilpotentOfLength_iff, ← top_le_iff] at hm ⊢
  exact hm.trans (upperCenter_mono Q hmn)

theorem isNilpotentOfLength_of_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) {n : ℕ} : IsNilpotentOfLength Q₁ n ↔ IsNilpotentOfLength Q₂ n := by
  simp only [isNilpotentOfLength_iff, ← upperCenter_map_mulEquiv e n]
  rw [← (mulEquivToLang e).congruenceOrderIso.map_top,
    (mulEquivToLang e).congruenceOrderIso.injective.eq_iff]

theorem isNilpotent_of_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) : IsNilpotent Q₁ ↔ IsNilpotent Q₂ :=
  exists_congr fun _ ↦ isNilpotentOfLength_of_mulEquiv e

/-- Third isomorphism theorem for left quasigroups: `Quot (β / α) ≃* Quot β`. -/
@[expose] noncomputable def quotQuotEquiv {Q : Type*} [LeftQuasigroup Q] {α β : Con Q}
    (h : α ≤ β) : Quot (quotCon h) ≃* Quot β :=
  quotKerEquivOfSurjective (quotLift α (quotMk β) fun _ _ hxy ↦ quotMk_eq_iff.mpr (h hxy))
    fun q ↦ by induction q using quotInduction with | h x => exact ⟨quotMk α x, rfl⟩

@[simp, grind =]
theorem quotQuotEquiv_quotMk {Q : Type*} [LeftQuasigroup Q] {α β : Con Q} (h : α ≤ β) (x : Q) :
    quotQuotEquiv h (quotMk (quotCon h) (quotMk α x)) = quotMk β x := rfl

theorem quotCon_upperCenter_one_le (Q : Type*) [LeftQuasigroup Q] (k : ℕ) :
    quotCon (upperCenter_one_le Q k) = upperCenter (Quot (centerCon Q)) k := by
  induction k with
  | zero =>
    ext q₁ q₂
    induction q₁ using quotInduction with | h x =>
    induction q₂ using quotInduction with | h y =>
    rw [upperCenter_zero, Congruence.bot_rel, quotCon_rel, upperCenter_one, quotMk_eq_iff]
  | succ k ih =>
    let α := centerCon Q
    let e : Quot (upperCenter Q (k + 1)) ≃* Quot (upperCenter (Quot α) k) :=
      quotEquivOfRel (quotMk α) (quotMk_surjective α) fun a b ↦ by rw [← ih, quotCon_rel]
    ext q₁ q₂
    induction q₁ using quotInduction with | h x =>
    induction q₂ using quotInduction with | h y =>
    rw [quotCon_rel, upperCenter_succ Q (k + 1), conCorrespondence_symm_apply_coe,
      Congruence.comap_rel, upperCenter_succ (Quot α) k, conCorrespondence_symm_apply_coe,
      Congruence.comap_rel]
    exact (centerCon_rel_mulEquiv e).symm

/-- If `Q` is nilpotent of length `n + 1`, then `Q / ζ_Q` is nilpotent of length `n`. -/
theorem isNilpotentOfLength_quot_centerCon {Q : Type*} [LeftQuasigroup Q] {n : ℕ}
    (h : IsNilpotentOfLength Q (n + 1)) : IsNilpotentOfLength (Quot (centerCon Q)) n := by
  rw [isNilpotentOfLength_iff, ← quotCon_upperCenter_one_le]
  ext q₁ q₂
  induction q₁ using quotInduction with | h x
  induction q₂ using quotInduction with | h y
  simp only [quotCon_rel, Congruence.top_rel, iff_true]
  exact h.symm ▸ Congruence.top_rel x y

/-- The quotient `Q / ζ_Q` of a nilpotent left quasigroup is nilpotent. -/
theorem IsNilpotent.quot_centerCon {Q : Type*} [LeftQuasigroup Q] (h : IsNilpotent Q) :
    IsNilpotent (Quot (centerCon Q)) := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero =>
    have hsub := (isNilpotentOfLength_zero_iff_subsingleton Q).mp hn
    exact ⟨0, (isNilpotentOfLength_zero_iff_subsingleton _).mpr ⟨fun a b ↦ by
      induction a using quotInduction with | h x
      induction b using quotInduction with | h y
      rw [Subsingleton.elim x y]⟩⟩
  | succ m => exact ⟨m, isNilpotentOfLength_quot_centerCon hn⟩

end CommutatorAndCenter

/-! ### `[CP, Lemma 5.1]` and Centralizers of Displacement Groups -/

section LemmaFromCP

private lemma isUnaryPolyOp_lmlt {Q : Type*} [LeftQuasigroup Q] (k : lmlt Q) :
    IsUnaryPolyOp leftQuasigroupLanguage (fun a ↦ k.1 a) ∧
      IsUnaryPolyOp leftQuasigroupLanguage (fun a ↦ k⁻¹.1 a) := by
  induction k using lmlt_induction with
  | hgen c =>
    refine ⟨?_, ?_⟩
    · refine IsUnaryPolyOp.funMap (L := leftQuasigroupLanguage) LeftQuasigroupOp.mul
        (g := ![fun _ ↦ c, fun a ↦ a]) fun i ↦ ?_
      fin_cases i; exacts [.const c, .id]
    · refine IsUnaryPolyOp.funMap (L := leftQuasigroupLanguage) LeftQuasigroupOp.ldiv
        (g := ![fun _ ↦ c, fun a ↦ a]) fun i ↦ ?_
      fin_cases i; exacts [.const c, .id]
  | hone => exact ⟨.id, .id⟩
  | hmul a b iha ihb =>
    refine ⟨iha.1.comp ihb.1, ?_⟩
    have heq : (fun x : Q ↦ (a * b)⁻¹.1 x) = fun x ↦ b⁻¹.1 (a⁻¹.1 x) := by
      ext x; rw [mul_inv_rev]; rfl
    exact heq ▸ ihb.2.comp iha.2
  | hinv _ iha => exact ⟨iha.2, by simpa only [inv_inv] using iha.1⟩

private lemma isUnaryPolyOp_comp_isPolyOp {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {ι : Type*} {p : M → M} {t : M → (ι → M) → M} (hp : IsUnaryPolyOp L p) (ht : IsPolyOp L t) :
    IsPolyOp L (fun a u ↦ p (t a u)) := by
  induction hp with
  | id => exact ht
  | const c => exact .const c
  | funMap f _ ih => exact .funMap f ih

private lemma isPolyOp_subst_fst {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {n₁ n₂ : ℕ} {s : M → (Fin n₁ → M) → M} {t : M → (Fin n₂ → M) → M}
    (hs : IsPolyOp L s) (ht : IsPolyOp L t) :
    IsPolyOp L (fun (a : M) (w : Fin (n₁ + n₂) → M) ↦
      s (t a (w ∘ Fin.natAdd n₁)) (w ∘ Fin.castAdd n₂)) := by
  induction hs with
  | fst => exact ht.reindex (Fin.natAdd n₁)
  | proj i => exact .proj (Fin.castAdd n₂ i)
  | const c => exact .const c
  | funMap f _ ih => exact IsPolyOp.funMap f ih

private lemma disRel_induction {Q : Type*} [LeftQuasigroup Q] (β : Con Q)
    {p : lmlt Q → Prop} (hone : p 1)
    (hmul_gen : ∀ (k : lmlt Q) (z w : Q), β z w → ∀ g, p g →
      p (k * leftMulGen z * (leftMulGen w)⁻¹ * k⁻¹ * g))
    {g : lmlt Q} (hg : g ∈ disRel (β : Q → Q → Prop)) : p g := by
  rw [disRel_def] at hg
  have hq : (∀ h, p h → p (g * h)) ∧ (∀ h, p h → p (g⁻¹ * h)) := by
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with ⟨k, z, w, hzw, rfl⟩
      refine ⟨fun h hh ↦ hmul_gen k z w hzw h hh, fun h hh ↦ ?_⟩
      have hinv : (k * leftMulGen z * (leftMulGen w)⁻¹ * k⁻¹)⁻¹ =
          k * leftMulGen w * (leftMulGen z)⁻¹ * k⁻¹ := by group
      rw [hinv]
      exact hmul_gen k w z (β.symm hzw) h hh
    | one => exact ⟨fun _ hh ↦ by simpa using hh, fun _ hh ↦ by simpa using hh⟩
    | mul _ _ _ _ iha ihb =>
      exact ⟨fun _ hh ↦ by rw [mul_assoc]; exact iha.1 _ (ihb.1 _ hh),
        fun _ hh ↦ by rw [mul_inv_rev, mul_assoc]; exact ihb.2 _ (iha.2 _ hh)⟩
    | inv _ _ iha => exact ⟨iha.2, by simpa only [inv_inv] using iha.1⟩
  simpa using hq.1 1 hone

private lemma disRel_exists_polyOp {Q : Type*} [LeftQuasigroup Q] (β : Con Q)
    {g : lmlt Q} (hg : g ∈ disRel (β : Q → Q → Prop)) :
    ∃ (n : ℕ) (t : Q → (Fin n → Q) → Q) (v₁ v₂ : Fin n → Q),
      IsPolyOp leftQuasigroupLanguage t ∧ (∀ i, β (v₁ i) (v₂ i)) ∧
      ∀ a : Q, t a v₁ = g.1 a ∧ t a v₂ = a := by
  refine disRel_induction (p := fun g ↦ ∃ (n : ℕ) (t : Q → (Fin n → Q) → Q) (v₁ v₂ : Fin n → Q),
    IsPolyOp leftQuasigroupLanguage t ∧ (∀ i, β (v₁ i) (v₂ i)) ∧
    ∀ a : Q, t a v₁ = g.1 a ∧ t a v₂ = a) β ?_ ?_ hg
  · exact ⟨0, fun a _ ↦ a, Fin.elim0, Fin.elim0, .fst, fun i ↦ i.elim0, fun _ ↦ ⟨rfl, rfl⟩⟩
  · intro k z w hzw r ⟨n, t, v₁, v₂, ht, hβ, heval⟩
    have hk := isUnaryPolyOp_lmlt k
    let s : Q → (Fin 2 → Q) → Q :=
      fun a u ↦ k.1 (u 0 * LeftQuasigroup.ldiv (u 1) (k⁻¹.1 a))
    have hld : IsPolyOp leftQuasigroupLanguage
        (fun a (u : Fin 2 → Q) ↦ LeftQuasigroup.ldiv (u 1) (k⁻¹.1 a)) := by
      refine IsPolyOp.funMap (L := leftQuasigroupLanguage) LeftQuasigroupOp.ldiv
        (g := ![fun _ u ↦ u 1, fun a _ ↦ k⁻¹.1 a]) fun j ↦ ?_
      fin_cases j; exacts [.proj 1, hk.2.isPolyOp_fst]
    have hs0 : IsPolyOp leftQuasigroupLanguage
        (fun a (u : Fin 2 → Q) ↦ u 0 * LeftQuasigroup.ldiv (u 1) (k⁻¹.1 a)) := by
      refine IsPolyOp.funMap (L := leftQuasigroupLanguage) LeftQuasigroupOp.mul
        (g := ![fun _ u ↦ u 0, fun a u ↦ LeftQuasigroup.ldiv (u 1) (k⁻¹.1 a)]) fun i ↦ ?_
      fin_cases i; exacts [.proj 0, hld]
    have hs : IsPolyOp leftQuasigroupLanguage s := isUnaryPolyOp_comp_isPolyOp hk.1 hs0
    let T : Q → (Fin (2 + n) → Q) → Q :=
      fun a u ↦ s (t a (u ∘ Fin.natAdd 2)) (u ∘ Fin.castAdd n)
    refine ⟨2 + n, T, Fin.addCases ![z, w] v₁, Fin.addCases ![w, w] v₂,
      isPolyOp_subst_fst hs ht, fun i ↦ ?_, fun a ↦ ⟨?_, ?_⟩⟩
    · induction i using Fin.addCases with
      | left j => fin_cases j <;> simp [hzw, β.refl w]
      | right j => simpa using hβ j
    · have hL : Fin.addCases ![z, w] v₁ ∘ Fin.castAdd n = ![z, w] := by ext i; simp
      have hR : Fin.addCases ![z, w] v₁ ∘ Fin.natAdd 2 = v₁ := by ext i; simp
      dsimp only [T]; rw [hL, hR, (heval a).1]; rfl
    · have hL : Fin.addCases ![w, w] v₂ ∘ Fin.castAdd n = ![w, w] := by ext i; simp
      have hR : Fin.addCases ![w, w] v₂ ∘ Fin.natAdd 2 = v₂ := by ext i; simp
      dsimp only [T]; rw [hL, hR, (heval a).2]
      change k.1 (w * LeftQuasigroup.ldiv w (k⁻¹.1 a)) = a
      rw [LeftQuasigroup.mul_ldiv_cancel]; change (k * k⁻¹).1 a = a; rw [mul_inv_cancel]; rfl

/-- `[CP, Lemma 5.1]` (second part): if $C(\alpha, \beta; 0_Q)$, then
$(\mathrm{Dis}_\beta)_x = (\mathrm{Dis}_\beta)_y$ whenever $x\,\alpha\,y$
(`Galois_3.tex:1071-1073`). -/
theorem centralizes_stabilizer_eq {Q : Type*} [LeftQuasigroup Q] {α β : Con Q}
    (h : Centralizes α β ⊥) {x y : Q} (hxy : α x y) {g : lmlt Q} (hg : g ∈ disRel β) :
    g.1 x = x ↔ g.1 y = y := by
  have hfwd : ∀ ⦃a b : Q⦄, α a b → g.1 a = a → g.1 b = b := fun a b hab ha ↦ by
    obtain ⟨n, t, v₁, v₂, ht, hβ, heval⟩ := disRel_exists_polyOp β hg
    have hta : (⊥ : Con Q).toSetoid (t a v₁) (t a v₂) := by
      change t a v₁ = t a v₂; rw [(heval a).1, (heval a).2, ha]
    have htb := h n t ht hab hβ hta
    change t b v₁ = t b v₂ at htb
    rwa [(heval b).1, (heval b).2] at htb
  exact ⟨hfwd hxy, hfwd (α.symm hxy)⟩

/-- `[CP, Lemma 5.1]` (first part): if $C(\alpha, \beta; 0_Q)$, then
$[\mathrm{Dis}_\alpha, \mathrm{Dis}_\beta] = 1$ (`Galois_3.tex:1071-1073`). -/
theorem centralizes_disRel_comm {Q : Type*} [LeftQuasigroup Q] {α β : Con Q}
    (h : Centralizes α β ⊥) : ∀ g ∈ disRel α, ∀ k ∈ disRel β, g * k = k * g := by
  have hgen : ∀ ⦃x y : Q⦄, α x y → ∀ k ∈ disRel β,
      (leftMulGen x * (leftMulGen y)⁻¹) * k = k * (leftMulGen x * (leftMulGen y)⁻¹) := by
    intro x y hxy k hk
    have hconj : (leftMulGen x)⁻¹ * k * leftMulGen x = (leftMulGen y)⁻¹ * k * leftMulGen y := by
      ext w
      change LeftQuasigroup.ldiv x (k.1 (x * w)) = LeftQuasigroup.ldiv y (k.1 (y * w))
      let c := LeftQuasigroup.ldiv x (k.1 (x * w))
      have hcβ : β c w := by
        have hldiv := β.ldiv_equiv (β.refl x) ((disRel_le_disUpper β hk).2 (x * w))
        rwa [LeftQuasigroup.ldiv_mul_cancel] at hldiv
      obtain ⟨n, t, v₁, v₂, ht, hβ, heval⟩ := disRel_exists_polyOp β ((disRel β).inv_mem hk)
      let s : Q → (Fin (n + 1) → Q) → Q :=
        fun a u ↦ t (a * (u ∘ Fin.natAdd n) 0) (u ∘ Fin.castAdd 1)
      have hmul : IsPolyOp leftQuasigroupLanguage (fun a (u : Fin 1 → Q) ↦ a * u 0) := by
        refine IsPolyOp.funMap (L := leftQuasigroupLanguage) LeftQuasigroupOp.mul
          (g := ![fun a _ ↦ a, fun _ u ↦ u 0]) fun i ↦ ?_
        fin_cases i; exacts [.fst, .proj 0]
      have hs : IsPolyOp leftQuasigroupLanguage s := isPolyOp_subst_fst ht hmul
      let u₁ : Fin (n + 1) → Q := Fin.addCases v₁ (fun _ : Fin 1 ↦ c)
      let u₂ : Fin (n + 1) → Q := Fin.addCases v₂ (fun _ : Fin 1 ↦ w)
      have hL1 : u₁ ∘ Fin.castAdd 1 = v₁ := by ext i; simp [u₁]
      have hL2 : u₂ ∘ Fin.castAdd 1 = v₂ := by ext i; simp [u₂]
      have hR1 : (u₁ ∘ Fin.natAdd n) 0 = c := by simp [u₁]
      have hR2 : (u₂ ∘ Fin.natAdd n) 0 = w := by simp [u₂]
      have hx_eq : (⊥ : Con Q).toSetoid (s x u₁) (s x u₂) := by
        change t (x * (u₁ ∘ Fin.natAdd n) 0) (u₁ ∘ Fin.castAdd 1) =
          t (x * (u₂ ∘ Fin.natAdd n) 0) (u₂ ∘ Fin.castAdd 1)
        rw [hL1, hL2, hR1, hR2, (heval (x * c)).1, (heval (x * w)).2,
          LeftQuasigroup.mul_ldiv_cancel x (k.1 (x * w))]
        change (k⁻¹ * k).1 (x * w) = x * w; rw [inv_mul_cancel]; rfl
      have hpad : ∀ i : Fin (n + 1), β (u₁ i) (u₂ i) := fun i ↦ by
        induction i using Fin.addCases with
        | left j => simpa [u₁, u₂] using hβ j
        | right _ => simpa [u₁, u₂] using hcβ
      have hy_eq := h (n + 1) s hs hxy hpad hx_eq
      change t (y * (u₁ ∘ Fin.natAdd n) 0) (u₁ ∘ Fin.castAdd 1) =
        t (y * (u₂ ∘ Fin.natAdd n) 0) (u₂ ∘ Fin.castAdd 1) at hy_eq
      rw [hL1, hL2, hR1, hR2, (heval (y * c)).1, (heval (y * w)).2] at hy_eq
      have hyc : y * c = k.1 (y * w) := by
        have := congrArg k.1 hy_eq
        change (k * k⁻¹).1 (y * c) = k.1 (y * w) at this
        rwa [mul_inv_cancel] at this
      exact LeftQuasigroup.eq_ldiv_iff.mpr hyc
    calc leftMulGen x * (leftMulGen y)⁻¹ * k
        = leftMulGen x * ((leftMulGen y)⁻¹ * k * leftMulGen y) * (leftMulGen y)⁻¹ := by group
      _ = leftMulGen x * ((leftMulGen x)⁻¹ * k * leftMulGen x) * (leftMulGen y)⁻¹ := by rw [hconj]
      _ = k * (leftMulGen x * (leftMulGen y)⁻¹) := by group
  intro g hg; rw [disRel_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem _ hm =>
    rcases hm with ⟨m, x, y, hxy, rfl⟩; intro k hk
    have hk' : m⁻¹ * k * m ∈ disRel β := by
      simpa only [inv_inv] using (disRel_normal β).conj_mem k hk m⁻¹
    calc (m * leftMulGen x * (leftMulGen y)⁻¹ * m⁻¹) * k
        = m * (leftMulGen x * (leftMulGen y)⁻¹ * (m⁻¹ * k * m)) * m⁻¹ := by group
      _ = m * ((m⁻¹ * k * m) * (leftMulGen x * (leftMulGen y)⁻¹)) * m⁻¹ := by
          rw [hgen hxy (m⁻¹ * k * m) hk']
      _ = k * (m * leftMulGen x * (leftMulGen y)⁻¹ * m⁻¹) := by group
  | one => intro k _; simp
  | mul a b _ _ iha ihb =>
    intro k hk; rw [mul_assoc, ihb k hk, ← mul_assoc, iha k hk, mul_assoc]
  | inv a _ iha =>
    intro k hk
    calc a⁻¹ * k = a⁻¹ * (k * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * k) * a⁻¹ := by rw [(iha k hk).symm]
      _ = k * a⁻¹ := by group

private lemma disRel_top_eq_dis (Q : Type*) [LeftQuasigroup Q] :
    disRel (⊤ : Con Q) = dis Q := by rw [dis_def]; congr 1

/-- `Corollary \ref{corollary from CP}` (first part): if $\alpha \le \zeta_Q$, then
$\mathrm{Dis}_\alpha$ commutes elementwise with $\mathrm{Dis}(Q)$ (`Galois_3.tex:1075-1077`). -/
theorem disRel_central_in_dis_of_le_centerCon {Q : Type*} [LeftQuasigroup Q] {α : Con Q}
    (hα : α ≤ centerCon Q) : ∀ g ∈ disRel α, ∀ k ∈ dis Q, g * k = k * g := by
  have hcent : Centralizes α ⊤ ⊥ := le_centerCon_iff.mp hα
  intro g hg k hk
  rw [← disRel_top_eq_dis Q] at hk
  exact centralizes_disRel_comm hcent g hg k hk

/-- `Corollary \ref{corollary from CP}` (center form): if $\alpha \le \zeta_Q$, then
$\mathrm{Dis}_\alpha$ lies in $Z(\mathrm{Dis}(Q))$ (`Galois_3.tex:1075-1077`). -/
theorem disRel_le_center_dis_of_le_centerCon {Q : Type*} [LeftQuasigroup Q] {α : Con Q}
    (hα : α ≤ centerCon Q) {g : lmlt Q} (hg : g ∈ disRel α) :
    (⟨g, disRel_le_dis α hg⟩ : dis Q) ∈ Subgroup.center (dis Q) := by
  rw [Subgroup.mem_center_iff]
  intro k
  exact Subtype.ext (disRel_central_in_dis_of_le_centerCon hα g hg k.1 k.2).symm

/-- `Corollary \ref{corollary from CP}` (second part): if $\alpha \le \zeta_Q$, then
$\mathrm{Dis}(Q)_x = \mathrm{Dis}(Q)_y$ whenever $x\,\alpha\,y$ (`Galois_3.tex:1075-1077`). -/
theorem disPointStabilizer_eq_of_le_centerCon {Q : Type*} [LeftQuasigroup Q] {α : Con Q}
    (hα : α ≤ centerCon Q) {x y : Q} (hxy : α x y) :
    disPointStabilizer Q x = disPointStabilizer Q y := by
  have hcent : Centralizes α ⊤ ⊥ := le_centerCon_iff.mp hα
  ext k
  simp only [mem_disPointStabilizer_iff]
  have hk : k.1 ∈ disRel (⊤ : Con Q) := by rw [disRel_top_eq_dis]; exact k.2
  exact centralizes_stabilizer_eq hcent hxy hk

end LemmaFromCP

/-! ### Central Extensions `CentralExt` and Fiber Congruences -/

/-- Central extension $\mathrm{Aff}(Q, A, g, f, \theta)$ of a left quasigroup `Q` by an abelian
group `A`, with multiplication $(x, a) \cdot (y, b) = (x \cdot y, g(a) + f(b) + \theta(x, y))$
(`Galois_3.tex:1088-1092`). -/
@[ext]
structure CentralExt (Q : Type u) (A : Type v) [LeftQuasigroup Q] [AddCommGroup A]
    (g : AddMonoid.End A) (f : A ≃+ A) (θ : Q → Q → A) : Type (max u v) where
  /-- Base coordinate in `Q`. -/
  fst : Q
  /-- Fiber coordinate in `A`. -/
  snd : A

namespace CentralExt

section Basic
variable {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
  {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A}

instance instDecidableEq [DecidableEq Q] [DecidableEq A] :
    DecidableEq (CentralExt Q A g f θ) :=
  fun p q ↦ decidable_of_iff (p.fst = q.fst ∧ p.snd = q.snd)
    ⟨fun ⟨h₁, h₂⟩ ↦ CentralExt.ext h₁ h₂, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩

instance instFintype [Fintype Q] [Fintype A] : Fintype (CentralExt Q A g f θ) :=
  Fintype.ofEquiv (Q × A)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ (p.fst, p.snd), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

instance instInhabited [Inhabited Q] : Inhabited (CentralExt Q A g f θ) := ⟨⟨default, 0⟩⟩

instance instNonempty [Nonempty Q] : Nonempty (CentralExt Q A g f θ) :=
  ⟨⟨Classical.arbitrary Q, 0⟩⟩

instance instNontrivial_of_left [Nontrivial Q] : Nontrivial (CentralExt Q A g f θ) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne Q
  ⟨⟨⟨x, 0⟩, ⟨y, 0⟩, fun h ↦ hxy (congrArg fst h)⟩⟩

instance instNontrivial_of_right [Nonempty Q] [Nontrivial A] : Nontrivial (CentralExt Q A g f θ) :=
  let x := Classical.arbitrary Q
  let ⟨a, b, hab⟩ := exists_pair_ne A
  ⟨⟨⟨x, a⟩, ⟨x, b⟩, fun h ↦ hab (congrArg snd h)⟩⟩

instance instLeftQuasigroup : LeftQuasigroup (CentralExt Q A g f θ) where
  mul p q := ⟨p.fst * q.fst, g p.snd + f q.snd + θ p.fst q.fst⟩
  ldiv p q :=
    ⟨LeftQuasigroup.ldiv p.fst q.fst,
      f.symm (q.snd - g p.snd - θ p.fst (LeftQuasigroup.ldiv p.fst q.fst))⟩
  mul_ldiv_cancel p q := CentralExt.ext (LeftQuasigroup.mul_ldiv_cancel p.fst q.fst) <| by
    change g p.snd + f (f.symm (q.snd - g p.snd -
      θ p.fst (LeftQuasigroup.ldiv p.fst q.fst))) + _ = q.snd
    rw [AddEquiv.apply_symm_apply]; abel
  ldiv_mul_cancel p q := CentralExt.ext (LeftQuasigroup.ldiv_mul_cancel p.fst q.fst) <| by
    change f.symm ((g p.snd + f q.snd + θ p.fst q.fst) - g p.snd -
      θ p.fst (LeftQuasigroup.ldiv p.fst (p.fst * q.fst))) = q.snd
    rw [LeftQuasigroup.ldiv_mul_cancel]
    have heq : g p.snd + f q.snd + θ p.fst q.fst - g p.snd - θ p.fst q.fst = f q.snd := by abel
    rw [heq, AddEquiv.symm_apply_apply]

@[simp, grind =]
theorem fst_mul (p q : CentralExt Q A g f θ) : (p * q).fst = p.fst * q.fst := rfl

@[simp, grind =]
theorem snd_mul (p q : CentralExt Q A g f θ) :
    (p * q).snd = g p.snd + f q.snd + θ p.fst q.fst := rfl

@[simp, grind =]
theorem fst_ldiv (p q : CentralExt Q A g f θ) :
    (LeftQuasigroup.ldiv p q).fst = LeftQuasigroup.ldiv p.fst q.fst := rfl

@[simp, grind =]
theorem snd_ldiv (p q : CentralExt Q A g f θ) :
    (LeftQuasigroup.ldiv p q).snd =
      f.symm (q.snd - g p.snd - θ p.fst (LeftQuasigroup.ldiv p.fst q.fst)) := rfl

/-- First projection homomorphism $p_1 : \mathrm{Aff}(Q, A, g, f, \theta) \to Q$
(`Galois_3.tex:1095`). -/
@[expose] def proj₁ : CentralExt Q A g f θ →ₙ* Q where
  toFun p := p.fst
  map_mul' _ _ := rfl

theorem proj₁_def :
    (proj₁ : CentralExt Q A g f θ →ₙ* Q) = { toFun := fst, map_mul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem proj₁_apply (p : CentralExt Q A g f θ) : (proj₁ p : Q) = p.fst := rfl

theorem proj₁_surjective : Function.Surjective (proj₁ : CentralExt Q A g f θ →ₙ* Q) :=
  fun x ↦ ⟨⟨x, 0⟩, rfl⟩

/-- When `Q` is a nonempty subsingleton, `CentralExt Q A g f θ` is isomorphic to
`AffineLQ A g f (θ q₀ q₀)` where `q₀ = Classical.arbitrary Q` (`Galois_3.tex:1098-1100`). -/
@[expose] noncomputable def subsingletonEquivAffineLQ [Subsingleton Q] [Nonempty Q]
    (θ : Q → Q → A) :
    CentralExt Q A g f θ ≃* AffineLQ A g f (θ (Classical.arbitrary Q) (Classical.arbitrary Q)) where
  toFun p := ⟨p.snd⟩
  invFun a := ⟨Classical.arbitrary Q, a.val⟩
  left_inv _ := CentralExt.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_mul' p₁ p₂ := by
    ext
    change g p₁.snd + f p₂.snd + θ p₁.fst p₂.fst =
      g p₁.snd + f p₂.snd + θ (Classical.arbitrary Q) (Classical.arbitrary Q)
    rw [Subsingleton.elim p₁.fst (Classical.arbitrary Q),
      Subsingleton.elim p₂.fst (Classical.arbitrary Q)]

@[simp, grind =]
theorem subsingletonEquivAffineLQ_apply [Subsingleton Q] [Nonempty Q] (θ : Q → Q → A)
    (p : CentralExt Q A g f θ) :
    subsingletonEquivAffineLQ θ p = ⟨p.snd⟩ := rfl

@[simp, grind =]
theorem subsingletonEquivAffineLQ_symm_apply [Subsingleton Q] [Nonempty Q] (θ : Q → Q → A)
    (a : AffineLQ A g f (θ (Classical.arbitrary Q) (Classical.arbitrary Q))) :
    (subsingletonEquivAffineLQ (Q := Q) θ).symm a = ⟨Classical.arbitrary Q, a.val⟩ := rfl

theorem isIdempotent_of (hidQ : Quasigroup.IsIdempotent Q)
    (hgf : ∀ a : A, g a + f a = a) (hθ : ∀ x : Q, θ x x = 0) :
    Quasigroup.IsIdempotent (CentralExt Q A g f θ) := fun p ↦
  CentralExt.ext (hidQ p.fst) (by simp [hgf p.snd, hθ p.fst])

/-- Characterization of idempotence for a central extension over a nonempty base `Q`
(`Galois_3.tex:1266`). -/
theorem isIdempotent_iff [Nonempty Q] :
    Quasigroup.IsIdempotent (CentralExt Q A g f θ) ↔
      Quasigroup.IsIdempotent Q ∧ (∀ a : A, g a + f a = a) ∧ (∀ x : Q, θ x x = 0) := by
  refine ⟨fun hid ↦ ⟨fun x ↦ congrArg fst (hid ⟨x, 0⟩), fun a ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hidQ, hgf, hθ⟩ ↦ isIdempotent_of hidQ hgf hθ⟩
  · obtain ⟨x₀⟩ := ‹Nonempty Q›
    have h0 := congrArg snd (hid ⟨x₀, 0⟩)
    simp only [snd_mul, map_zero, zero_add] at h0
    simpa only [snd_mul, h0, add_zero] using congrArg snd (hid ⟨x₀, a⟩)
  · simpa only [snd_mul, map_zero, zero_add] using congrArg snd (hid ⟨x, 0⟩)

end Basic

end CentralExt

section CentralExtTermsAndAction

open CentralExt

/-- Specialization of `CentralExt` to `Q = PUnit` identified with `AffineLQ A g f c`. -/
@[expose] noncomputable def punitEquivAffineLQ {A : Type v} [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} (c : A) :
    CentralExt PUnit.{u + 1} A g f (fun _ _ ↦ c) ≃* AffineLQ A g f c :=
  CentralExt.subsingletonEquivAffineLQ (fun _ _ ↦ c)

@[simp, grind =]
theorem punitEquivAffineLQ_apply {A : Type v} [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} (c : A)
    (p : CentralExt PUnit.{u + 1} A g f (fun _ _ ↦ c)) :
    punitEquivAffineLQ c p = ⟨p.snd⟩ := rfl

@[simp, grind =]
theorem punitEquivAffineLQ_symm_apply {A : Type v} [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} (c : A) (a : AffineLQ A g f c) :
    (punitEquivAffineLQ c : CentralExt PUnit.{u + 1} A g f (fun _ _ ↦ c) ≃* _).symm a =
      ⟨PUnit.unit, a.val⟩ := rfl

/-- `Lemma \ref{on terms of central ext}`: every `n`-ary term operation on `CentralExt Q A g f θ`
acts on the base as `t^Q` and on the fiber as an affine endomorphism sum plus a base term
(`Galois_3.tex:1103-1129`). -/
theorem term_realize_centralExt {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A} {n : ℕ}
    (t : leftQuasigroupLanguage.Term (Fin n)) :
    ∃ (G : Fin n → AddMonoid.End A) (Θ : (Fin n → Q) → A),
      ∀ v : Fin n → CentralExt Q A g f θ,
        (t.realize v).fst = t.realize (fun i ↦ (v i).fst) ∧
        (t.realize v).snd = (∑ i, G i (v i).snd) + Θ (fun i ↦ (v i).fst) := by
  induction t with
  | var j =>
    refine ⟨fun i ↦ if i = j then (1 : AddMonoid.End A) else 0, fun _ ↦ 0, fun v ↦ ⟨rfl, ?_⟩⟩
    have hrw : (fun i : Fin n ↦ (if i = j then (1 : AddMonoid.End A) else 0) (v i).snd) =
        fun i : Fin n ↦ if i = j then (v j).snd else 0 := by
      ext i; split_ifs with h <;> simp [h]
    change (v j).snd = _; rw [hrw, Finset.sum_ite_eq']; simp
  | func op ts ih =>
    choose G Θ hts using ih
    cases op with
    | mul =>
      refine ⟨fun i ↦ g.comp (G 0 i) + f.toAddMonoidHom.comp (G 1 i),
        fun x ↦ g (Θ 0 x) + f (Θ 1 x) + θ ((ts 0).realize x) ((ts 1).realize x), fun v ↦ ⟨?_, ?_⟩⟩
      · exact congrArg₂ (· * ·) (hts 0 v).1 (hts 1 v).1
      · change ((ts 0).realize v * (ts 1).realize v).snd = _
        rw [snd_mul, (hts 0 v).1, (hts 1 v).1, (hts 0 v).2, (hts 1 v).2]
        let bx := fun i ↦ (v i).fst
        have hL : g ((∑ i, (G 0 i) (v i).snd) + Θ 0 bx) +
              f ((∑ i, (G 1 i) (v i).snd) + Θ 1 bx) +
              θ ((ts 0).realize bx) ((ts 1).realize bx) =
            (∑ i, (g ((G 0 i) (v i).snd) + f ((G 1 i) (v i).snd))) +
              (g (Θ 0 bx) + f (Θ 1 bx) + θ ((ts 0).realize bx) ((ts 1).realize bx)) := by
          simp only [map_add, map_sum, Finset.sum_add_distrib]; abel
        exact hL.trans (congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ rfl))
    | ldiv =>
      refine ⟨fun i ↦ f.symm.toAddMonoidHom.comp (G 1 i) -
          f.symm.toAddMonoidHom.comp (g.comp (G 0 i)),
        fun x ↦ f.symm (Θ 1 x - g (Θ 0 x) -
          θ ((ts 0).realize x) (LeftQuasigroup.ldiv ((ts 0).realize x) ((ts 1).realize x))),
        fun v ↦ ⟨?_, ?_⟩⟩
      · exact congrArg₂ LeftQuasigroup.ldiv (hts 0 v).1 (hts 1 v).1
      · change (LeftQuasigroup.ldiv ((ts 0).realize v) ((ts 1).realize v)).snd = _
        rw [snd_ldiv, (hts 0 v).1, (hts 1 v).1, (hts 0 v).2, (hts 1 v).2]
        let bx := fun i ↦ (v i).fst
        have hL : f.symm (((∑ i, (G 1 i) (v i).snd) + Θ 1 bx) -
              g ((∑ i, (G 0 i) (v i).snd) + Θ 0 bx) - θ ((ts 0).realize bx)
                (LeftQuasigroup.ldiv ((ts 0).realize bx) ((ts 1).realize bx))) =
            (∑ i, (f.symm ((G 1 i) (v i).snd) - f.symm (g ((G 0 i) (v i).snd)))) +
              f.symm (Θ 1 bx - g (Θ 0 bx) - θ ((ts 0).realize bx)
                (LeftQuasigroup.ldiv ((ts 0).realize bx) ((ts 1).realize bx))) := by
          simp only [map_sub, map_add, map_sum, Finset.sum_sub_distrib]; abel
        exact hL.trans (congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ rfl))

private lemma fst_cons {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A} {n : ℕ}
    (p : CentralExt Q A g f θ) (z : Fin n → CentralExt Q A g f θ) :
    (fun i ↦ ((Fin.cons p z : Fin (n + 1) → CentralExt Q A g f θ) i).fst) =
      Fin.cons p.fst (fun i ↦ (z i).fst) :=
  fin_comp_cons fst p z

/-- `Corollary \ref{ker_p_1}`: $\ker p_1$ is a central congruence of `CentralExt Q A g f θ`
(`Galois_3.tex:1131-1149`). -/
theorem isCentralCon_ker_proj₁ {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A} :
    IsCentralCon (Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q)) := by
  rw [isCentralCon_iff, centralizes_iff_term]
  intro n t p q z u hpq _ htz
  rw [Congruence.bot_rel] at htz ⊢
  rw [Con.ker_rel, proj₁_apply, proj₁_apply] at hpq
  obtain ⟨G, Θ, ht⟩ := term_realize_centralExt (Q := Q) (A := A) (g := g) (f := f) (θ := θ) t
  have hz := ht (Fin.cons p z); have hu := ht (Fin.cons p u)
  have hqz := ht (Fin.cons q z); have hqu := ht (Fin.cons q u)
  have hfst : t.realize (Fin.cons q.fst (fun i ↦ (z i).fst)) =
      t.realize (Fin.cons q.fst (fun i ↦ (u i).fst)) := by
    have hp := congrArg fst htz; rwa [hz.1, hu.1, fst_cons, fst_cons, hpq] at hp
  have hsnd : (∑ i : Fin n, G i.succ (z i).snd) + Θ (Fin.cons q.fst (fun i ↦ (z i).fst)) =
      (∑ i : Fin n, G i.succ (u i).snd) + Θ (Fin.cons q.fst (fun i ↦ (u i).fst)) := by
    have hps := congrArg snd htz
    rw [hz.2, hu.2, fst_cons, fst_cons] at hps
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc] at hps
    simpa only [hpq] using add_left_cancel hps
  refine CentralExt.ext (by rw [hqz.1, hqu.1, fst_cons, fst_cons]; exact hfst) ?_
  rw [hqz.2, hqu.2, fst_cons, fst_cons]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]
  exact congrArg (G 0 q.snd + ·) hsnd

theorem ker_proj₁_le_centerCon {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A} :
    Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q) ≤ centerCon (CentralExt Q A g f θ) :=
  le_centerCon_iff.mpr isCentralCon_ker_proj₁

private lemma addEquiv_zsmul_eq_toEquiv_zpow {A : Type*} [AddCommGroup A] (f : A ≃+ A)
    (k : ℤ) (v : A) : ((k • f : AddAut A) : A → A) v = (f.toEquiv ^ k) v := by
  have hnat : ∀ (φ : A ≃+ A) (n : ℕ) (w : A),
      (((n : ℕ) • φ : AddAut A) : A → A) w = (φ.toEquiv ^ n) w := fun φ n w ↦ by
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
      rw [add_nsmul, one_nsmul, AddAut.add_apply, pow_succ, Equiv.Perm.mul_apply, ih]; rfl
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast] using hnat f n v
  | negSucc n =>
    have h1 : (Int.negSucc n • f : AddAut A) = ((n + 1 : ℕ) • (-f) : AddAut A) := by
      rw [negSucc_zsmul]
      refine (eq_neg_of_add_eq_zero_left ?_).symm
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul (-f) (n + 1), succ_nsmul' f (n + 1), add_assoc, ← add_assoc (-f),
          neg_add_cancel, zero_add, ih]
    have h2 : (f.toEquiv ^ Int.negSucc n : Equiv.Perm A) = (-f : AddAut A).toEquiv ^ (n + 1) := by
      rw [zpow_negSucc, ← inv_pow]; rfl
    rw [h1, h2]; exact hnat (-f) (n + 1) v

private lemma leftMulGen_conj_shift {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A}
    (p : CentralExt Q A g f θ) (σ : CentralExt Q A g f θ → CentralExt Q A g f θ) (v : A)
    (hσ : ∀ y c, σ ⟨y, c⟩ = ⟨y, c + v⟩) (y : Q) (c : A) :
    (leftMulGen p).1 (σ ((leftMulGen p)⁻¹.1 ⟨y, c⟩)) = ⟨y, c + f v⟩ := by
  change p * σ (LeftQuasigroup.ldiv p ⟨y, c⟩) = _
  have hld : LeftQuasigroup.ldiv p ⟨y, c⟩ = ⟨LeftQuasigroup.ldiv p.fst y,
      f.symm (c - g p.snd - θ p.fst (LeftQuasigroup.ldiv p.fst y))⟩ := rfl
  rw [hld, hσ]
  exact CentralExt.ext (LeftQuasigroup.mul_ldiv_cancel p.fst y)
    (by simp only [snd_mul, map_add, AddEquiv.apply_symm_apply]; abel)

private lemma leftMulGen_inv_conj_shift {Q : Type u} {A : Type v} [LeftQuasigroup Q]
    [AddCommGroup A] {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A}
    (p : CentralExt Q A g f θ) (σ : CentralExt Q A g f θ → CentralExt Q A g f θ) (v : A)
    (hσ : ∀ y c, σ ⟨y, c⟩ = ⟨y, c + v⟩) (y : Q) (c : A) :
    (leftMulGen p)⁻¹.1 (σ ((leftMulGen p).1 ⟨y, c⟩)) = ⟨y, c + f.symm v⟩ := by
  change LeftQuasigroup.ldiv p (σ (p * ⟨y, c⟩)) = _
  have hmul : p * ⟨y, c⟩ = ⟨p.fst * y, g p.snd + f c + θ p.fst y⟩ := rfl
  rw [hmul, hσ]
  refine CentralExt.ext (LeftQuasigroup.ldiv_mul_cancel p.fst y) ?_
  simp only [snd_ldiv, LeftQuasigroup.ldiv_mul_cancel]
  have heq : g p.snd + f c + θ p.fst y + v - g p.snd - θ p.fst y = f c + v := by abel
  rw [heq, map_add, AddEquiv.symm_apply_apply]

private lemma lmlt_conj_fiber_shift {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A}
    (h : lmlt (CentralExt Q A g f θ)) :
    ∃ k : ℤ,
      (∀ (σ : CentralExt Q A g f θ → CentralExt Q A g f θ) (v : A),
        (∀ y c, σ ⟨y, c⟩ = ⟨y, c + v⟩) →
        ∀ y c, h.1 (σ (h⁻¹.1 ⟨y, c⟩)) = ⟨y, c + (f.toEquiv ^ k) v⟩) ∧
      (∀ (σ : CentralExt Q A g f θ → CentralExt Q A g f θ) (v : A),
        (∀ y c, σ ⟨y, c⟩ = ⟨y, c + v⟩) →
        ∀ y c, h⁻¹.1 (σ (h.1 ⟨y, c⟩)) = ⟨y, c + (f.toEquiv ^ (-k)) v⟩) := by
  induction h using lmlt_induction with
  | hgen p =>
    exact ⟨1, fun σ v hσ y c ↦ by simpa using leftMulGen_conj_shift p σ v hσ y c,
      fun σ v hσ y c ↦ by simpa using leftMulGen_inv_conj_shift p σ v hσ y c⟩
  | hone =>
    exact ⟨0, fun σ v hσ y c ↦ by simpa using hσ y c, fun σ v hσ y c ↦ by simpa using hσ y c⟩
  | hmul a b iha ihb =>
    obtain ⟨ka, hka₁, hka₂⟩ := iha; obtain ⟨kb, hkb₁, hkb₂⟩ := ihb
    refine ⟨ka + kb, fun σ v hσ y c ↦ ?_, fun σ v hσ y c ↦ ?_⟩
    · have h1 : (a * b).1 (σ ((a * b)⁻¹.1 ⟨y, c⟩)) =
          a.1 (b.1 (σ (b⁻¹.1 (a⁻¹.1 ⟨y, c⟩)))) := by rw [mul_inv_rev]; rfl
      rw [h1, hka₁ (fun p ↦ b.1 (σ (b⁻¹.1 p))) ((f.toEquiv ^ kb) v) (hkb₁ σ v hσ) y c,
        zpow_add, Equiv.Perm.mul_apply]
    · have h1 : (a * b)⁻¹.1 (σ ((a * b).1 ⟨y, c⟩)) =
          b⁻¹.1 (a⁻¹.1 (σ (a.1 (b.1 ⟨y, c⟩)))) := by rw [mul_inv_rev]; rfl
      rw [h1, hkb₂ (fun p ↦ a⁻¹.1 (σ (a.1 p))) ((f.toEquiv ^ (-ka)) v) (hka₂ σ v hσ) y c,
        neg_add, add_comm (-ka) (-kb), zpow_add, Equiv.Perm.mul_apply]
  | hinv _ iha =>
    obtain ⟨ka, hka₁, hka₂⟩ := iha
    exact ⟨-ka, hka₂, fun σ v hσ y c ↦ by simpa only [neg_neg, inv_inv] using hka₁ σ v hσ y c⟩

private lemma leftMulGen_fiber_mul_inv {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A} (x y : Q) (a b c : A) :
    (leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
        (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹).1 ⟨y, c⟩ = ⟨y, c + g (a - b)⟩ := by
  change (⟨x, a⟩ : CentralExt Q A g f θ) * LeftQuasigroup.ldiv ⟨x, b⟩ ⟨y, c⟩ = _
  exact CentralExt.ext (LeftQuasigroup.mul_ldiv_cancel x y)
    (by simp only [snd_mul, snd_ldiv, fst_ldiv, map_sub, AddEquiv.apply_symm_apply]; abel)

/-- Explicit conjugate action formula `(8)` for `zpow` of a generator
(`Galois_3.tex:1154`). -/
theorem conj_zpow_leftMulGen_mul_inv {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A}
    (p : CentralExt Q A g f θ) (k : ℤ) (x y : Q) (a b c : A) :
    ((leftMulGen p ^ k) * leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
        (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹ * (leftMulGen p ^ k)⁻¹).1 ⟨y, c⟩ =
      ⟨y, c + (f.toEquiv ^ k) (g (a - b))⟩ := by
  have hpow : ∀ (e : lmlt (CentralExt Q A g f θ)) (φ : Equiv.Perm A)
      (he : ∀ (σ : CentralExt Q A g f θ → CentralExt Q A g f θ) (v : A),
        (∀ y' c', σ ⟨y', c'⟩ = ⟨y', c' + v⟩) →
        ∀ y' c', e.1 (σ (e⁻¹.1 ⟨y', c'⟩)) = ⟨y', c' + φ v⟩) (n : ℕ) (y' : Q) (c' : A),
      ((e ^ n) * leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
          (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹ * (e ^ n)⁻¹).1 ⟨y', c'⟩ =
        ⟨y', c' + (φ ^ n) (g (a - b))⟩ := by
    intro e φ he n y' c'; induction n generalizing y' c' with
    | zero =>
      simpa only [pow_zero, one_mul, inv_one, mul_one, Equiv.Perm.coe_one, id_eq] using
        leftMulGen_fiber_mul_inv (Q := Q) (A := A) (g := g) (f := f) (θ := θ) x y' a b c'
    | succ n ih =>
      have hsplit : (e ^ (n + 1)) * leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
          (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹ * (e ^ (n + 1))⁻¹ =
          e * ((e ^ n) * leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
            (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹ * (e ^ n)⁻¹) * e⁻¹ := by
        rw [pow_succ']; group
      have hact : (e * ((e ^ n) * leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
          (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹ * (e ^ n)⁻¹) * e⁻¹).1 ⟨y', c'⟩ =
          e.1 (((e ^ n) * leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
            (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹ * (e ^ n)⁻¹).1
            (e⁻¹.1 ⟨y', c'⟩)) := rfl
      rw [hsplit, hact, he _ ((φ ^ n) (g (a - b))) ih y' c', pow_succ', Equiv.Perm.mul_apply]
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      hpow (leftMulGen p) f.toEquiv (fun σ v hσ y' c' ↦ leftMulGen_conj_shift p σ v hσ y' c') n y c
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]
    exact hpow (leftMulGen p)⁻¹ f.toEquiv⁻¹ (fun σ v hσ y' c' ↦ by
      rw [inv_inv]; exact leftMulGen_inv_conj_shift p σ v hσ y' c') (n + 1) y c

/-- General conjugate action formula `(8)` for arbitrary $h \in \mathrm{LMlt}(E)$
(`Galois_3.tex:1154`). -/
theorem disRel_ker_proj₁_action {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A}
    (h : lmlt (CentralExt Q A g f θ)) :
    ∃ k : ℤ, ∀ x y : Q, ∀ a b c : A,
      (h * leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
          (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹ * h⁻¹).1 ⟨y, c⟩ =
        ⟨y, c + (f.toEquiv ^ k) (g (a - b))⟩ := by
  obtain ⟨k, hk, _⟩ := lmlt_conj_fiber_shift h
  refine ⟨k, fun x y a b c ↦ ?_⟩
  have hinner : ∀ y' c', (leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
      (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹).1 ⟨y', c'⟩ = ⟨y', c' + g (a - b)⟩ :=
    fun y' c' ↦ leftMulGen_fiber_mul_inv x y' a b c'
  have hassoc : h * leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
        (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹ * h⁻¹ =
      h * (leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
        (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹) * h⁻¹ := by group
  rw [hassoc]; exact hk _ (g (a - b)) hinner y c

theorem disRel_ker_proj₁_action_zsmul {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
    {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A}
    (h : lmlt (CentralExt Q A g f θ)) :
    ∃ k : ℤ, ∀ x y : Q, ∀ a b c : A,
      (h * leftMulGen (⟨x, a⟩ : CentralExt Q A g f θ) *
          (leftMulGen (⟨x, b⟩ : CentralExt Q A g f θ))⁻¹ * h⁻¹).1 ⟨y, c⟩ =
        ⟨y, c + ((k • f : AddAut A) : A → A) (g (a - b))⟩ := by
  obtain ⟨k, hk⟩ := disRel_ker_proj₁_action h
  exact ⟨k, fun x y a b c ↦ by rw [hk x y a b c, addEquiv_zsmul_eq_toEquiv_zpow]⟩

end CentralExtTermsAndAction

namespace CentralExt

section FiberCongruence

variable {Q : Type u} {A : Type v} [LeftQuasigroup Q] [AddCommGroup A]
  {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q → Q → A}

private def fiberSetoid (N : AddSubgroup A) : Setoid (CentralExt Q A g f θ) where
  r p q := p.fst = q.fst ∧ p.snd - q.snd ∈ N
  iseqv :=
    { refl := fun _ ↦ ⟨rfl, by simp⟩
      symm := fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, by simpa using N.neg_mem h₂⟩
      trans := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨h₁.trans h₃, by simpa using N.add_mem h₂ h₄⟩ }

theorem fiberCon_map_eq_iff (N : AddSubgroup A) :
    N.map f.toAddMonoidHom = N ↔ ∀ a : A, a ∈ N ↔ f a ∈ N := by
  refine ⟨fun h a ↦ ⟨fun ha ↦ h ▸ ⟨a, ha, rfl⟩, fun hfa ↦ ?_⟩, fun h ↦ ?_⟩
  · rcases (h.symm ▸ hfa : f a ∈ N.map f.toAddMonoidHom) with ⟨b, hb, hfb⟩
    exact (f.injective hfb) ▸ hb
  · ext a
    refine ⟨?_, fun ha ↦ ⟨f.symm a, (h _).mpr (by simpa using ha), f.apply_symm_apply a⟩⟩
    rintro ⟨b, hb, rfl⟩; exact (h b).mp hb

/-- `Lemma \ref{lemma quandle central ext}`: congruence $\alpha_N$ on a central extension induced
by a subgroup $N \le A$ satisfying $g(N) \le N = f(N)$ (`Galois_3.tex:1158-1194`). -/
def fiberCon (N : AddSubgroup A) (hgN : N.map g ≤ N) (hfN : N.map f.toAddMonoidHom = N) :
    Con (CentralExt Q A g f θ) :=
  Con.mk' (fiberSetoid N)
    (fun {p₁ p₂ q₁ q₂} ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩ ↦ by
      refine ⟨by simp [hp₁, hq₁], ?_⟩; simp only [snd_mul]
      have hθ : θ p₁.fst q₁.fst = θ p₂.fst q₂.fst := by rw [hp₁, hq₁]
      have heq : (g p₁.snd + f q₁.snd + θ p₁.fst q₁.fst) -
            (g p₂.snd + f q₂.snd + θ p₂.fst q₂.fst) =
          g (p₁.snd - p₂.snd) + f (q₁.snd - q₂.snd) := by rw [hθ, map_sub, map_sub]; abel
      rw [heq]; exact N.add_mem (hgN ⟨_, hp₂, rfl⟩) (((fiberCon_map_eq_iff N).mp hfN _).mp hq₂))
    (fun {p₁ p₂ q₁ q₂} ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩ ↦ by
      refine ⟨by simp [hp₁, hq₁], ?_⟩; simp only [snd_ldiv]
      have hθ : θ p₁.fst (LeftQuasigroup.ldiv p₁.fst q₁.fst) =
          θ p₂.fst (LeftQuasigroup.ldiv p₂.fst q₂.fst) := by rw [hp₁, hq₁]
      have heq : f.symm (q₁.snd - g p₁.snd - θ p₁.fst (LeftQuasigroup.ldiv p₁.fst q₁.fst)) -
            f.symm (q₂.snd - g p₂.snd - θ p₂.fst (LeftQuasigroup.ldiv p₂.fst q₂.fst)) =
          f.symm ((q₁.snd - q₂.snd) - g (p₁.snd - p₂.snd)) := by
        rw [hθ, ← map_sub, map_sub g]; congr 1; abel
      rw [heq, (fiberCon_map_eq_iff N).mp hfN, AddEquiv.apply_symm_apply]
      exact N.sub_mem hq₂ (hgN ⟨_, hp₂, rfl⟩))

@[simp, grind =]
theorem fiberCon_rel (N : AddSubgroup A) (hgN : N.map g ≤ N) (hfN : N.map f.toAddMonoidHom = N)
    {p q : CentralExt Q A g f θ} :
    fiberCon N hgN hfN p q ↔ p.fst = q.fst ∧ p.snd - q.snd ∈ N := Iff.rfl

theorem fiberCon_top :
    fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) ⊤
        le_top ((fiberCon_map_eq_iff ⊤).mpr fun _ ↦ Iff.rfl) =
      Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q) := by
  ext p q; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩

theorem ker_proj₁_idempotentClass (hid : Quasigroup.IsIdempotent Q) (x : Q) :
    quotMk (Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q)) ⟨x, 0⟩ *
        quotMk (Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q)) ⟨x, 0⟩ =
      quotMk (Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q)) ⟨x, 0⟩ := by
  rw [quotMk_mul, quotMk_eq_iff, Con.ker_rel, proj₁_apply, proj₁_apply, fst_mul]; exact hid x

theorem fiberCon_idempotentClass (N : AddSubgroup A) (hgN : N.map g ≤ N)
    (hfN : N.map f.toAddMonoidHom = N) (hid : Quasigroup.IsIdempotent Q) {x : Q}
    (hθ : θ x x ∈ N) :
    quotMk (fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN) ⟨x, 0⟩ *
        quotMk (fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN) ⟨x, 0⟩ =
      quotMk (fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN) ⟨x, 0⟩ := by
  rw [quotMk_mul, quotMk_eq_iff, fiberCon_rel]; exact ⟨hid x, by simpa using hθ⟩

private def orbitSubgroup (N : AddSubgroup A) (g : AddMonoid.End A) (f : A ≃+ A) :
    AddSubgroup A :=
  AddSubgroup.closure {v : A | ∃ (a : A) (k : ℤ), a ∈ N ∧ v = (f.toEquiv ^ k) (g a)}

private lemma orbitSubgroup_le (N : AddSubgroup A) (hgN : N.map g ≤ N)
    (hfN : N.map f.toAddMonoidHom = N) : orbitSubgroup N g f ≤ N := by
  have hf := (fiberCon_map_eq_iff N).mp hfN
  rw [orbitSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨a, k, ha, rfl⟩
  have hga : g a ∈ N := hgN ⟨a, ha, rfl⟩
  cases k with
  | ofNat n =>
    induction n with
    | zero => simpa using hga
    | succ n ih =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
      exact (hf _).mp (by simpa [Int.ofNat_eq_natCast] using ih)
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    induction n with
    | zero => rw [pow_one]; exact (hf _).mpr (by simpa using hga)
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hf _).mpr (by simpa using ih)

/-- Orbit characterization of `disRel (fiberCon N)` on `CentralExt Q A g f θ`
(`Galois_3.tex:1203-1205`). -/
theorem mem_orbit_disRel_fiberCon_iff (N : AddSubgroup A) (hgN : N.map g ≤ N)
    (hfN : N.map f.toAddMonoidHom = N) (x y : Q) (b : A) :
    orbitSetoid (disRel (fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN))
        ⟨y, b⟩ ⟨x, 0⟩ ↔
      y = x ∧ b ∈ AddSubgroup.closure
        {v : A | ∃ (a : A) (k : ℤ), a ∈ N ∧ v = (f.toEquiv ^ k) (g a)} := by
  let α := fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, heq⟩
    have hact : ∀ u ∈ disRel α, ∀ z : Q, ∀ c : A,
        (u.1 ⟨z, c⟩).fst = z ∧ (u.1 ⟨z, c⟩).snd - c ∈ orbitSubgroup N g f := by
      intro u hu; rw [disRel_def] at hu
      induction hu using Subgroup.closure_induction with
      | mem _ hm =>
        rcases hm with ⟨h, ⟨z₁, a₁⟩, ⟨z₂, a₂⟩, hp, rfl⟩
        rw [fiberCon_rel] at hp; obtain ⟨rfl, ha⟩ := hp
        obtain ⟨k, hk⟩ := disRel_ker_proj₁_action h
        intro z c; rw [hk z₁ z a₁ a₂ c]
        have hmem : (f.toEquiv ^ k) (g (a₁ - a₂)) ∈ orbitSubgroup N g f :=
          AddSubgroup.subset_closure ⟨a₁ - a₂, k, ha, rfl⟩
        exact ⟨rfl, by simpa using hmem⟩
      | one => intro z c; exact ⟨rfl, by simp⟩
      | mul u₁ u₂ _ _ ih₁ ih₂ =>
        intro z c; obtain ⟨hz2, hc2⟩ := ih₂ z c
        have hz1 := ih₁ (u₂.1 ⟨z, c⟩).fst (u₂.1 ⟨z, c⟩).snd
        refine ⟨hz1.1.trans hz2, ?_⟩; change (u₁.1 (u₂.1 ⟨z, c⟩)).snd - c ∈ _
        have hdiff : (u₁.1 (u₂.1 ⟨z, c⟩)).snd - c = (u₁.1 (u₂.1 ⟨z, c⟩)).snd -
            (u₂.1 ⟨z, c⟩).snd + ((u₂.1 ⟨z, c⟩).snd - c) := by abel
        rw [hdiff]; exact (orbitSubgroup N g f).add_mem hz1.2 hc2
      | inv u _ ih =>
        intro z c; have hinv := ih (u⁻¹.1 ⟨z, c⟩).fst (u⁻¹.1 ⟨z, c⟩).snd
        have hactu : u.1 ⟨(u⁻¹.1 ⟨z, c⟩).fst, (u⁻¹.1 ⟨z, c⟩).snd⟩ = ⟨z, c⟩ := by
          change (u * u⁻¹).1 ⟨z, c⟩ = ⟨z, c⟩; rw [mul_inv_cancel]; rfl
        rw [hactu] at hinv
        exact ⟨hinv.1.symm, by simpa using (orbitSubgroup N g f).neg_mem hinv.2⟩
    obtain ⟨hx, hb⟩ := hact w hw x 0; rw [← congrArg snd heq] at hb
    exact ⟨(congrArg fst heq).trans hx, by simpa only [orbitSubgroup, sub_zero] using hb⟩
  · rintro ⟨rfl, hb⟩
    have hshift : ∀ v ∈ orbitSubgroup N g f,
        ∃ w ∈ disRel α, ∀ z c, w.1 ⟨z, c⟩ = ⟨z, c + v⟩ := by
      intro v hv
      refine AddSubgroup.closure_induction (p := fun v _ ↦
        ∃ w ∈ disRel α, ∀ z c, w.1 ⟨z, c⟩ = ⟨z, c + v⟩) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, k, ha, rfl⟩
        refine ⟨(leftMulGen (⟨y, 0⟩ : CentralExt Q A g f θ) ^ k) *
          leftMulGen (⟨y, a⟩ : CentralExt Q A g f θ) *
          (leftMulGen (⟨y, 0⟩ : CentralExt Q A g f θ))⁻¹ *
          (leftMulGen (⟨y, 0⟩ : CentralExt Q A g f θ) ^ k)⁻¹,
          mem_disRel_gen _ (by simp [α, ha]), fun z c ↦ ?_⟩
        simpa only [sub_zero] using conj_zpow_leftMulGen_mul_inv ⟨y, 0⟩ k y z a 0 c
      · exact ⟨1, (disRel α).one_mem, fun z c ↦ by simp⟩
      · rintro v₁ v₂ _ _ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩
        refine ⟨w₁ * w₂, (disRel α).mul_mem hw₁ hw₂, fun z c ↦ ?_⟩
        change w₁.1 (w₂.1 ⟨z, c⟩) = _; rw [h2, h1, add_assoc, add_comm v₂ v₁, ← add_assoc]
      · rintro w₀ _ ⟨w, hw, hwv⟩
        refine ⟨w⁻¹, (disRel α).inv_mem hw, fun z c ↦ ?_⟩
        apply w.1.injective; change (w * w⁻¹).1 ⟨z, c⟩ = w.1 ⟨z, c + -w₀⟩
        rw [mul_inv_cancel, hwv]; simp [add_assoc]
    obtain ⟨w, hw, hact⟩ := hshift b hb; exact ⟨w, hw, by rw [hact y 0, zero_add]⟩

private lemma lmlt_subalgebra_zpow_fst (S : Subalgebra (CentralExt Q A g f θ)) (p : S) (k : ℤ)
    (q : S) : ((leftMulGen p ^ k).1 q).1 = (leftMulGen p.1 ^ k).1 q.1 := by
  have hnat : ∀ (n : ℕ) (s : S),
      ((leftMulGen p ^ n).1 s).1 = (leftMulGen p.1 ^ n).1 s.1 := fun n ↦ by
    induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; rw [pow_succ', pow_succ']; exact congrArg (p.1 * ·) (ih s)
  have hneg : ∀ (n : ℕ) (s : S),
      (((leftMulGen p)⁻¹ ^ n).1 s).1 = ((leftMulGen p.1)⁻¹ ^ n).1 s.1 := fun n ↦ by
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s; rw [pow_succ', pow_succ']; exact congrArg (LeftQuasigroup.ldiv p.1) (ih s)
  cases k with
  | ofNat n => simpa using hnat n q
  | negSucc n => simpa only [zpow_negSucc, inv_pow] using hneg (n + 1) q

/-- Sharper `fiberCon` form of `Lemma \ref{lemma quandle central ext_0}`: if `Q` is idempotent,
`θ x x ∈ N`, and `fiberCon N = O_{Dis_{fiberCon N}}`, then the block of `⟨x, 0⟩` under
`fiberCon N` is connected by its own displacement group (`Galois_3.tex:1197-1206`). -/
theorem isConnectedBy_dis_fiber_of_orbitCongruence_disRel_fiberCon_eq
    {N : AddSubgroup A} (hgN : N.map g ≤ N) (hfN : N.map f.toAddMonoidHom = N)
    (hid : Quasigroup.IsIdempotent Q)
    (horb : fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN =
      orbitCongruence
        (disRelCon (fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN)))
    (x : Q) (hθ : θ x x ∈ N) :
    IsConnectedBy
      (Subalgebra.ofIdempotentClass (fiberCon_idempotentClass N hgN hfN hid hθ))
      (dis (Subalgebra.ofIdempotentClass (fiberCon_idempotentClass N hgN hfN hid hθ))) := by
  let α := fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN
  let S := Subalgebra.ofIdempotentClass (fiberCon_idempotentClass (θ := θ) N hgN hfN hid hθ)
  have hbase : (⟨x, 0⟩ : CentralExt Q A g f θ) ∈ S := α.refl ⟨x, 0⟩
  have hmem_of_N : ∀ a ∈ N, (⟨x, a⟩ : CentralExt Q A g f θ) ∈ S := fun a ha ↦ by
    change α ⟨x, 0⟩ ⟨x, a⟩; rw [fiberCon_rel]; exact ⟨rfl, by simpa using N.neg_mem ha⟩
  have hshiftS : ∀ (v : A) (hv : v ∈ orbitSubgroup N g f), ∃ d ∈ dis S,
      d.1 ⟨⟨x, 0⟩, hbase⟩ = ⟨⟨x, v⟩, hmem_of_N v (orbitSubgroup_le N hgN hfN hv)⟩ := by
    intro v hv
    have hex : ∃ d ∈ dis S, ∀ c : A, (hc : (⟨x, c⟩ : CentralExt Q A g f θ) ∈ S) →
        (d.1 ⟨⟨x, c⟩, hc⟩).1 = ⟨x, c + v⟩ := by
      refine AddSubgroup.closure_induction (p := fun v _ ↦
        ∃ d ∈ dis S, ∀ c : A, (hc : (⟨x, c⟩ : CentralExt Q A g f θ) ∈ S) →
          (d.1 ⟨⟨x, c⟩, hc⟩).1 = ⟨x, c + v⟩) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, k, ha, rfl⟩
        let p₀ : S := ⟨⟨x, 0⟩, hbase⟩; let pa : S := ⟨⟨x, a⟩, hmem_of_N a ha⟩
        let d : lmlt S :=
          (leftMulGen p₀ ^ k) * leftMulGen pa * (leftMulGen p₀)⁻¹ * (leftMulGen p₀ ^ k)⁻¹
        refine ⟨d, mem_disRel_gen _ trivial, fun c hc ↦ ?_⟩
        let q : S := ⟨⟨x, c⟩, hc⟩
        have h1 : (((leftMulGen p₀ ^ k)⁻¹).1 q).1 = ((leftMulGen p₀.1 ^ k)⁻¹).1 q.1 := by
          simpa only [← zpow_neg] using lmlt_subalgebra_zpow_fst S p₀ (-k) q
        let r : S := (leftMulGen pa * (leftMulGen p₀)⁻¹ * (leftMulGen p₀ ^ k)⁻¹).1 q
        have h2 : r.1 =
            (leftMulGen pa.1 * (leftMulGen p₀.1)⁻¹ * (leftMulGen p₀.1 ^ k)⁻¹).1 q.1 := by
          change pa.1 * LeftQuasigroup.ldiv p₀.1 (((leftMulGen p₀ ^ k)⁻¹).1 q).1 = _; rw [h1]; rfl
        have h3 : (d.1 q).1 = ((leftMulGen p₀.1 ^ k) * leftMulGen pa.1 *
            (leftMulGen p₀.1)⁻¹ * (leftMulGen p₀.1 ^ k)⁻¹).1 q.1 := by
          have hr := lmlt_subalgebra_zpow_fst S p₀ k r
          change ((leftMulGen p₀ ^ k).1 r).1 = _; rw [hr, h2]; rfl
        rw [h3]; simpa only [sub_zero] using conj_zpow_leftMulGen_mul_inv ⟨x, 0⟩ k x x a 0 c
      · exact ⟨1, (dis S).one_mem, fun c _ ↦ by simp⟩
      · rintro v₁ v₂ _ _ ⟨d₁, hd₁, h1⟩ ⟨d₂, hd₂, h2⟩
        refine ⟨d₁ * d₂, (dis S).mul_mem hd₁ hd₂, fun c hc ↦ ?_⟩
        have hc₂ : (⟨x, c + v₂⟩ : CentralExt Q A g f θ) ∈ S := by
          have hmem := (d₂.1 ⟨⟨x, c⟩, hc⟩).2; rwa [h2 c hc] at hmem
        have h2' : d₂.1 ⟨⟨x, c⟩, hc⟩ = ⟨⟨x, c + v₂⟩, hc₂⟩ := Subtype.ext (h2 c hc)
        change (d₁.1 (d₂.1 ⟨⟨x, c⟩, hc⟩)).1 = _
        rw [h2', h1 (c + v₂) hc₂, add_assoc, add_comm v₂ v₁, ← add_assoc]
      · rintro w₀ _ ⟨d, hd, hdv⟩
        refine ⟨d⁻¹, (dis S).inv_mem hd, fun c hc ↦ ?_⟩
        have hmemv : (⟨x, w₀⟩ : CentralExt Q A g f θ) ∈ S := by
          have := (d.1 ⟨⟨x, 0⟩, hbase⟩).2; rwa [hdv 0 hbase, zero_add] at this
        have hcv : (⟨x, c + -w₀⟩ : CentralExt Q A g f θ) ∈ S := by
          have hcx : α ⟨x, 0⟩ ⟨x, c⟩ := hc; have hvx : α ⟨x, 0⟩ ⟨x, w₀⟩ := hmemv
          rw [fiberCon_rel] at hcx hvx
          have hsub : (0 : A) - (c + -w₀) = (0 - c) - (0 - w₀) := by abel
          change α ⟨x, 0⟩ ⟨x, c + -w₀⟩; rw [fiberCon_rel]; exact ⟨rfl, hsub ▸ N.sub_mem hcx.2 hvx.2⟩
        have hinv_apply : d⁻¹.1 ⟨⟨x, c⟩, hc⟩ = ⟨⟨x, c + -w₀⟩, hcv⟩ := by
          rw [← (Subtype.ext (by rw [hdv (c + -w₀) hcv]; simp [add_assoc]) :
            d.1 ⟨⟨x, c + -w₀⟩, hcv⟩ = ⟨⟨x, c⟩, hc⟩)]
          change (d⁻¹ * d).1 ⟨⟨x, c + -w₀⟩, hcv⟩ = _; rw [inv_mul_cancel]; rfl
        exact congrArg Subtype.val hinv_apply
    obtain ⟨d, hd, hd0⟩ := hex
    exact ⟨d, hd, Subtype.ext (by simpa only [zero_add] using hd0 0 hbase)⟩
  have hreach : ∀ p : S, ∃ d ∈ dis S, d.1 ⟨⟨x, 0⟩, hbase⟩ = p := fun ⟨⟨y, b⟩, hp⟩ ↦ by
    have hα : α ⟨y, b⟩ ⟨x, 0⟩ := α.symm hp
    dsimp only [α] at hα; rw [horb, orbitCongruence_rel] at hα
    obtain ⟨rfl, hbH⟩ := (mem_orbit_disRel_fiberCon_iff N hgN hfN x y b).mp hα
    exact hshiftS b hbH
  rw [isConnectedBy_iff]; intro p₁ p₂
  obtain ⟨d₁, hd₁, h1⟩ := hreach p₁; obtain ⟨d₂, hd₂, h2⟩ := hreach p₂
  refine ⟨d₁ * d₂⁻¹, (dis S).mul_mem hd₁ ((dis S).inv_mem hd₂), ?_⟩
  change p₁ = d₁.1 (d₂⁻¹.1 p₂)
  rw [← h2, show d₂⁻¹.1 (d₂.1 ⟨⟨x, 0⟩, hbase⟩) = (d₂⁻¹ * d₂).1 ⟨⟨x, 0⟩, hbase⟩ from rfl,
    inv_mul_cancel]; exact h1.symm

theorem isConnected_fiber_of_orbitCongruence_disRel_fiberCon_eq
    {N : AddSubgroup A} (hgN : N.map g ≤ N) (hfN : N.map f.toAddMonoidHom = N)
    (hid : Quasigroup.IsIdempotent Q)
    (horb : fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN =
      orbitCongruence
        (disRelCon (fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) N hgN hfN)))
    (x : Q) (hθ : θ x x ∈ N) :
    IsConnected (Subalgebra.ofIdempotentClass (fiberCon_idempotentClass N hgN hfN hid hθ)) :=
  (isConnectedBy_dis_fiber_of_orbitCongruence_disRel_fiberCon_eq hgN hfN hid horb x hθ).isConnected

/-- `Lemma \ref{lemma quandle central ext_0}`: if `Q` is idempotent and $\alpha = \ker p_1$
satisfies $\alpha = \mathcal{O}_{\mathrm{Dis}_\alpha}$, then every block $[x]_\alpha$ is
connected (`Galois_3.tex:1197-1206`). -/
theorem isConnectedBy_dis_fiber_of_orbitCongruence_disRel_eq
    (hid : Quasigroup.IsIdempotent Q)
    (horb : Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q) =
      orbitCongruence (disRelCon (Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q))))
    (x : Q) :
    IsConnectedBy
      (Subalgebra.ofIdempotentClass (ker_proj₁_idempotentClass (g := g) (f := f) (θ := θ) hid x))
      (dis (Subalgebra.ofIdempotentClass
        (ker_proj₁_idempotentClass (g := g) (f := f) (θ := θ) hid x))) := by
  let hfT : (⊤ : AddSubgroup A).map f.toAddMonoidHom = ⊤ :=
    (fiberCon_map_eq_iff ⊤).mpr fun _ ↦ Iff.rfl
  have horbTop : fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) ⊤ le_top hfT =
      orbitCongruence (disRelCon (fiberCon (Q := Q) (A := A) (g := g) (f := f) (θ := θ) ⊤
        le_top hfT)) := by rwa [fiberCon_top]
  have hS :
      Subalgebra.ofIdempotentClass
        (fiberCon_idempotentClass (Q := Q) (A := A) (g := g) (f := f) (θ := θ)
          ⊤ le_top hfT hid (x := x) trivial) =
      Subalgebra.ofIdempotentClass
        (ker_proj₁_idempotentClass (g := g) (f := f) (θ := θ) hid x) := by
    ext p
    exact ⟨fun h ↦ by simpa [Con.ker_rel] using h.1, fun h ↦ by
      simp only [Subalgebra.mem_ofIdempotentClass, Con.ker_rel, proj₁_apply] at h
      exact ⟨h, trivial⟩⟩
  rw [← hS]
  exact isConnectedBy_dis_fiber_of_orbitCongruence_disRel_fiberCon_eq
    (Q := Q) (A := A) (g := g) (f := f) (θ := θ) (N := ⊤) le_top hfT hid horbTop x trivial

theorem isConnected_fiber_of_orbitCongruence_disRel_eq
    (hid : Quasigroup.IsIdempotent Q)
    (horb : Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q) =
      orbitCongruence (disRelCon (Con.ker (proj₁ : CentralExt Q A g f θ →ₙ* Q))))
    (x : Q) :
    IsConnected
      (Subalgebra.ofIdempotentClass (ker_proj₁_idempotentClass (g := g) (f := f) (θ := θ) hid x)) :=
  (isConnectedBy_dis_fiber_of_orbitCongruence_disRel_eq hid horb x).isConnected

end FiberCongruence

end CentralExt

end Papers.arxiv_2311_14574
