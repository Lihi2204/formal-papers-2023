module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.SkewBrace.Nilpotency
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.SetTheory.Cardinal.EventuallyConst

/-!
# Transfinite Central Series for Skew Left Braces and Groups

Transfinite upper and lower central series, hypercenters, and hypocenters for skew left braces
and groups, supporting Section 4 of arXiv:2310.07474.

## Main declarations

- **Skew left brace transfinite central series**:
  `Papers.arxiv_2310_07474.transfiniteUpperCentral`,
  `Papers.arxiv_2310_07474.hypercenter`,
  `Papers.arxiv_2310_07474.transfiniteLowerCentral`,
  `Papers.arxiv_2310_07474.hypocenter`,
  `Papers.arxiv_2310_07474.mem_sSup_directed_ideal_iff`,
  `Papers.arxiv_2310_07474.center_quotient_hypercenter_eq_bot`.
- **Group transfinite upper central series**:
  `Papers.arxiv_2310_07474.groupTransfiniteUpperCentral`,
  `Papers.arxiv_2310_07474.IsTransfinitelyHypercentral`.

## Source correspondence

- `main.tex` (arXiv:2310.07474):
  - `\label{sec:nilp}` (Central nilpotency of braces): `transfiniteUpperCentral`, `hypercenter`,
    `transfiniteLowerCentral`, `hypocenter`, `groupTransfiniteUpperCentral`,
    `IsTransfinitelyHypercentral`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

/-! ### 1. Skew Left Brace Transfinite Upper and Lower Central Series -/

section TransfiniteSeries

universe u

variable {A B : Type u} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Helper for proving monotonicity of an ordinal-indexed sequence from successor and limit
clauses. -/
theorem monotone_of_succ_limit {α : Type*} [CompleteLattice α] {f : Ordinal.{u} → α}
    (hsucc : ∀ γ, f γ ≤ f (γ + 1))
    (hlim : ∀ o, Order.IsSuccLimit o → ∀ β < o, f β ≤ f o) : Monotone f := by
  intro a b hab
  induction b using WellFoundedLT.induction generalizing a with
  | ind b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine Ordinal.limitRecOn b
        (motive := fun b ↦ (∀ c < b, ∀ d ≤ c, f d ≤ f c) → a < b → f a ≤ f b) ?_ ?_ ?_ ih hlt
      · intro _ h0; exact (not_lt_bot h0).elim
      · intro c _ ih' hac; exact (ih' c (Order.lt_succ c) a (Order.lt_add_one_iff.mp hac)).trans
          (hsucc c)
      · intro o ho _ _ hao; exact hlim o ho a hao

/-- Directed-union membership in a supremum of a nonempty directed family of ideals. -/
theorem mem_sSup_directed_ideal_iff {ι : Type*} {f : ι → Ideal A}
    (hdir : Directed (· ≤ ·) f) (hne : Nonempty ι) {a : A} :
    a ∈ sSup {I : Ideal A | ∃ i : ι, I = f i} ↔ ∃ i : ι, a ∈ f i := by
  let U : Ideal A :=
    { carrier := {x : A | ∃ i : ι, x ∈ f i}
      zero_mem' := hne.elim fun i ↦ ⟨i, zero_mem _⟩
      add_mem' := fun ⟨i, hi⟩ ⟨j, hj⟩ ↦
        let ⟨k, hik, hjk⟩ := hdir i j; ⟨k, add_mem (hik hi) (hjk hj)⟩
      neg_mem' := fun ⟨i, hi⟩ ↦ ⟨i, neg_mem hi⟩
      mul_mem' := fun ⟨i, hi⟩ ⟨j, hj⟩ ↦
        let ⟨k, hik, hjk⟩ := hdir i j; ⟨k, mul_mem (hik hi) (hjk hj)⟩
      inv_mem' := fun ⟨i, hi⟩ ↦ ⟨i, inv_mem hi⟩
      add_normal' := fun _ ⟨i, hi⟩ g ↦ ⟨i, (f i).add_conj_mem hi g⟩
      lambda_mem' := fun g _ ⟨i, hi⟩ ↦ ⟨i, (f i).lambdaFun_mem g hi⟩
      star_right_mem' := fun _ ⟨i, hi⟩ g ↦ ⟨i, (f i).star_mem_right hi g⟩ }
  have hU_eq : sSup {I : Ideal A | ∃ i : ι, I = f i} = U :=
    le_antisymm (sSup_le fun _ ⟨i, hi⟩ _ hx ↦ ⟨i, hi ▸ hx⟩)
      (fun _ ⟨i, hi⟩ ↦ le_sSup (s := {I : Ideal A | ∃ i : ι, I = f i}) ⟨i, rfl⟩ hi)
  exact SetLike.ext_iff.mp hU_eq a

variable (A) in
/-- The **transfinite upper central series** $\zeta_\alpha(A)$ (`transfiniteUpperCentral A α`)
indexed by ordinals $\alpha : \mathrm{Ordinal}.\{u\}$. -/
noncomputable def transfiniteUpperCentral (α : Ordinal.{u}) : Ideal A :=
  Ordinal.limitRecOn α (⊥ : Ideal A)
    (fun _ I ↦ (center (A ⧸ I.toAddSubgroup)).comap (Ideal.Quotient.mk I))
    (fun o _ f ↦ sSup {I : Ideal A | ∃ β : Ordinal.{u}, ∃ hβ : β < o, I = f β hβ})

variable (A) in
@[simp, grind =]
theorem transfiniteUpperCentral_zero : transfiniteUpperCentral A 0 = ⊥ :=
  Ordinal.limitRecOn_zero _ _ _

variable (A) in
@[simp, grind =]
theorem transfiniteUpperCentral_add_one (α : Ordinal.{u}) :
    transfiniteUpperCentral A (α + 1) =
      (center (A ⧸ (transfiniteUpperCentral A α).toAddSubgroup)).comap
        (Ideal.Quotient.mk (transfiniteUpperCentral A α)) :=
  Ordinal.limitRecOn_add_one _ _ _ _

variable (A) in
/-- `Order.succ` form of the successor recurrence for `transfiniteUpperCentral`. -/
theorem transfiniteUpperCentral_succ (α : Ordinal.{u}) :
    transfiniteUpperCentral A (Order.succ α) =
      (center (A ⧸ (transfiniteUpperCentral A α).toAddSubgroup)).comap
        (Ideal.Quotient.mk (transfiniteUpperCentral A α)) := by
  rw [Order.succ_eq_add_one, transfiniteUpperCentral_add_one]

variable (A) in
/-- Limit recurrence for `transfiniteUpperCentral`. -/
theorem transfiniteUpperCentral_limit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    transfiniteUpperCentral A o =
      sSup {I : Ideal A | ∃ β : Ordinal.{u}, β < o ∧ I = transfiniteUpperCentral A β} := by
  unfold transfiniteUpperCentral; rw [Ordinal.limitRecOn_limit _ _ _ _ ho]; congr 1; ext I
  exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h⟩, fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h⟩⟩

variable (A) in
@[simp, grind =]
theorem transfiniteUpperCentral_natCast (n : ℕ) :
    transfiniteUpperCentral A (n : Ordinal.{u}) = upperCentralSeries A n := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Nat.cast_succ, transfiniteUpperCentral_add_one, ih, upperCentralSeries_succ]

/-- Step inclusion $\zeta_\alpha(A) \le \zeta_{\alpha+1}(A)$. -/
theorem le_transfiniteUpperCentral_add_one (α : Ordinal.{u}) :
    transfiniteUpperCentral A α ≤ transfiniteUpperCentral A (α + 1) := by
  rw [transfiniteUpperCentral_add_one]; intro a ha
  change Ideal.Quotient.mk (transfiniteUpperCentral A α) a ∈
    center (A ⧸ (transfiniteUpperCentral A α).toAddSubgroup)
  rw [(Ideal.Quotient.mk_eq_zero_iff _).mpr ha]; exact zero_mem _

/-- Monotonicity of `transfiniteUpperCentral A`. -/
theorem transfiniteUpperCentral_mono : Monotone (transfiniteUpperCentral A) :=
  monotone_of_succ_limit le_transfiniteUpperCentral_add_one fun o ho β hβ ↦ by
    rw [transfiniteUpperCentral_limit A ho]; exact le_sSup ⟨β, hβ, rfl⟩

/-- Elementwise characterization of `transfiniteUpperCentral A (α + 1)`. -/
theorem mem_transfiniteUpperCentral_add_one_iff {α : Ordinal.{u}} {a : A} :
    a ∈ transfiniteUpperCentral A (α + 1) ↔
      (∀ b : A, star a b ∈ transfiniteUpperCentral A α) ∧
        (∀ b : A, star b a ∈ transfiniteUpperCentral A α) ∧
          ∀ b : A, a + b - a - b ∈ transfiniteUpperCentral A α := by
  rw [transfiniteUpperCentral_add_one]
  let q := Ideal.Quotient.mk (transfiniteUpperCentral A α)
  change q a ∈ center (A ⧸ (transfiniteUpperCentral A α).toAddSubgroup) ↔ _
  rw [mem_center_iff_star_eq_zero]
  refine and_congr
    ⟨fun h b ↦ (Ideal.Quotient.mk_eq_zero_iff _).mp (by rw [q.map_star]; exact h (q b)),
     fun h y ↦ let ⟨b, hb⟩ := Ideal.Quotient.mk_surjective _ y
       hb ▸ (q.map_star a b).symm ▸ (Ideal.Quotient.mk_eq_zero_iff _).mpr (h b)⟩
    (and_congr
      ⟨fun h b ↦ (Ideal.Quotient.mk_eq_zero_iff _).mp (by rw [q.map_star]; exact h (q b)),
       fun h y ↦ let ⟨b, hb⟩ := Ideal.Quotient.mk_surjective _ y
         hb ▸ (q.map_star b a).symm ▸ (Ideal.Quotient.mk_eq_zero_iff _).mpr (h b)⟩
      ⟨fun h b ↦ (Ideal.Quotient.mk_eq_zero_iff _).mp (by
         rw [q.map_sub, q.map_sub, q.map_add]; exact h (q b)),
       fun h y ↦ by
         obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (transfiniteUpperCentral A α) y
         rw [← q.map_add, ← q.map_sub, ← q.map_sub]
         exact (Ideal.Quotient.mk_eq_zero_iff _).mpr (h b)⟩)

/-- Directed-union membership at a limit ordinal $o$. -/
theorem mem_transfiniteUpperCentral_limit_iff {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    {x : A} : x ∈ transfiniteUpperCentral A o ↔
      ∃ β : Ordinal.{u}, β < o ∧ x ∈ transfiniteUpperCentral A β := by
  rw [transfiniteUpperCentral_limit A ho]
  have hset : {I : Ideal A | ∃ β : Ordinal.{u}, β < o ∧ I = transfiniteUpperCentral A β} =
      {I : Ideal A | ∃ β : {β : Ordinal.{u} // β < o}, I = transfiniteUpperCentral A β.1} := by
    ext I; exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨⟨β, hβ⟩, h⟩, fun ⟨⟨β, hβ⟩, h⟩ ↦ ⟨β, hβ, h⟩⟩
  rw [hset, mem_sSup_directed_ideal_iff
    (fun ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦ ⟨⟨max β₁ β₂, max_lt h₁ h₂⟩,
      transfiniteUpperCentral_mono (le_max_left _ _),
      transfiniteUpperCentral_mono (le_max_right _ _)⟩) ⟨⟨0, ho.bot_lt⟩⟩]
  exact ⟨fun ⟨⟨β, hβ⟩, hx⟩ ↦ ⟨β, hβ, hx⟩, fun ⟨β, hβ, hx⟩ ↦ ⟨⟨β, hβ⟩, hx⟩⟩

/-- Surjective skew left brace homomorphisms transport `transfiniteUpperCentral` forward. -/
theorem map_transfiniteUpperCentral_le {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    (α : Ordinal.{u}) : (transfiniteUpperCentral A α).map hf ≤ transfiniteUpperCentral B α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ (transfiniteUpperCentral A α).map hf ≤ transfiniteUpperCentral B α)
    ?_ ?_ ?_
  · rw [transfiniteUpperCentral_zero, transfiniteUpperCentral_zero]
    rintro _ ⟨a, ha, rfl⟩; rw [Ideal.mem_bot.mp ha, f.map_zero]; exact zero_mem _
  · intro α ih; rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ transfiniteUpperCentral A (α + 1) := ha
    rw [mem_transfiniteUpperCentral_add_one_iff] at ha' ⊢
    refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_star]; exact ih ⟨_, ha'.1 x, rfl⟩
    · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_star]; exact ih ⟨_, ha'.2.1 x, rfl⟩
    · obtain ⟨x, rfl⟩ := hf b
      rw [← f.map_add, ← f.map_sub, ← f.map_sub]; exact ih ⟨_, ha'.2.2 x, rfl⟩
  · intro o ho ih; rintro _ ⟨a, ha, rfl⟩
    obtain ⟨β, hβ, haβ⟩ := (mem_transfiniteUpperCentral_limit_iff ho).mp ha
    exact (mem_transfiniteUpperCentral_limit_iff ho).mpr ⟨β, hβ, ih β hβ ⟨a, haβ, rfl⟩⟩

private instance instSmallIdeal : Small.{u} (Ideal A) :=
  small_of_injective (f := fun I : Ideal A ↦ (I : Set A)) SetLike.coe_injective

variable (A) in
/-- Stabilization of the transfinite upper central series. -/
theorem exists_transfiniteUpperCentral_add_one_eq :
    ∃ α : Ordinal.{u}, transfiniteUpperCentral A (α + 1) = transfiniteUpperCentral A α := by
  obtain ⟨α, hα⟩ := Filter.eventuallyConst_atTop.mp
    (Ordinal.eventuallyConst_of_monotone (transfiniteUpperCentral_mono (A := A)))
  exact ⟨α, hα (α + 1) (Order.le_succ α)⟩

variable (A) in
/-- The **hypercenter** $\overline{\zeta}(A)$ (`hypercenter A : Ideal A`) of $A$. -/
noncomputable def hypercenter : Ideal A :=
  sSup {I : Ideal A | ∃ α : Ordinal.{u}, I = transfiniteUpperCentral A α}

variable (A) in
theorem hypercenter_def :
    hypercenter A = sSup {I : Ideal A | ∃ α : Ordinal.{u}, I = transfiniteUpperCentral A α} := by
  rfl

/-- Every term $\zeta_\alpha(A)$ is contained in $\overline{\zeta}(A)$. -/
theorem transfiniteUpperCentral_le_hypercenter (α : Ordinal.{u}) :
    transfiniteUpperCentral A α ≤ hypercenter A := le_sSup ⟨α, rfl⟩

/-- Directed-union membership in `hypercenter A`. -/
theorem mem_hypercenter_iff {x : A} :
    x ∈ hypercenter A ↔ ∃ α : Ordinal.{u}, x ∈ transfiniteUpperCentral A α :=
  mem_sSup_directed_ideal_iff
    (fun α β ↦ ⟨max α β, transfiniteUpperCentral_mono (le_max_left _ _),
      transfiniteUpperCentral_mono (le_max_right _ _)⟩) ⟨0⟩

variable (A) in
/-- The hypercenter is attained at some ordinal $\alpha : \mathrm{Ordinal}.\{u\}$. -/
theorem exists_transfiniteUpperCentral_eq_hypercenter :
    ∃ α : Ordinal.{u}, transfiniteUpperCentral A α = hypercenter A := by
  obtain ⟨α, hα⟩ := Filter.eventuallyConst_atTop.mp
    (Ordinal.eventuallyConst_of_monotone (transfiniteUpperCentral_mono (A := A)))
  refine ⟨α, le_antisymm (transfiniteUpperCentral_le_hypercenter α) (sSup_le ?_)⟩
  rintro _ ⟨β, rfl⟩
  exact (le_total α β).elim (fun h ↦ (hα β h).le) (fun h ↦ transfiniteUpperCentral_mono h)

variable (A) in
/-- The quotient $A / \overline{\zeta}(A)$ has trivial center. -/
theorem center_quotient_hypercenter_eq_bot : center (A ⧸ (hypercenter A).toAddSubgroup) = ⊥ := by
  obtain ⟨α, hα⟩ := exists_transfiniteUpperCentral_eq_hypercenter A
  have hstab : transfiniteUpperCentral A (α + 1) = transfiniteUpperCentral A α :=
    le_antisymm (hα ▸ transfiniteUpperCentral_le_hypercenter (α + 1))
      (le_transfiniteUpperCentral_add_one α)
  rw [eq_bot_iff]; intro q hq
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (hypercenter A) q
  have hmem := mem_center_iff_star_eq_zero.mp hq
  have ha : a ∈ transfiniteUpperCentral A (α + 1) := by
    rw [mem_transfiniteUpperCentral_add_one_iff]
    refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
    · rw [hα, ← Ideal.Quotient.mk_eq_zero_iff, (Ideal.Quotient.mk _).map_star]; exact hmem.1 _
    · rw [hα, ← Ideal.Quotient.mk_eq_zero_iff, (Ideal.Quotient.mk _).map_star]; exact hmem.2.1 _
    · rw [hα, ← Ideal.Quotient.mk_eq_zero_iff, (Ideal.Quotient.mk _).map_sub,
        (Ideal.Quotient.mk _).map_sub, (Ideal.Quotient.mk _).map_add]; exact hmem.2.2 _
  rw [hstab, hα] at ha
  exact Ideal.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff (hypercenter A)).mpr ha)

variable (A) in
/-- The **transfinite lower central series** $\Gamma_{1+\alpha}(A)$
(`transfiniteLowerCentral A α : Ideal A`). -/
noncomputable def transfiniteLowerCentral (α : Ordinal.{u}) : Ideal A :=
  Ordinal.limitRecOn α (⊤ : Ideal A) (fun _ I ↦ idealCommutator I ⊤)
    (fun o _ f ↦ sInf {I : Ideal A | ∃ β : Ordinal.{u}, ∃ hβ : β < o, I = f β hβ})

variable (A) in
@[simp, grind =]
theorem transfiniteLowerCentral_zero : transfiniteLowerCentral A 0 = ⊤ :=
  Ordinal.limitRecOn_zero _ _ _

variable (A) in
@[simp, grind =]
theorem transfiniteLowerCentral_add_one (α : Ordinal.{u}) :
    transfiniteLowerCentral A (α + 1) = idealCommutator (transfiniteLowerCentral A α) ⊤ :=
  Ordinal.limitRecOn_add_one _ _ _ _

variable (A) in
/-- Limit recurrence for `transfiniteLowerCentral`. -/
theorem transfiniteLowerCentral_limit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    transfiniteLowerCentral A o =
      sInf {I : Ideal A | ∃ β : Ordinal.{u}, β < o ∧ I = transfiniteLowerCentral A β} := by
  unfold transfiniteLowerCentral; rw [Ordinal.limitRecOn_limit _ _ _ _ ho]; congr 1; ext I
  exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h⟩, fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h⟩⟩

variable (A) in
@[simp, grind =]
theorem transfiniteLowerCentral_natCast (n : ℕ) :
    transfiniteLowerCentral A (n : Ordinal.{u}) = lowerCentralSeries A n := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Nat.cast_succ, transfiniteLowerCentral_add_one, ih, lowerCentralSeries_succ]

/-- Antitonicity of `transfiniteLowerCentral A`. -/
theorem transfiniteLowerCentral_antitone : Antitone (transfiniteLowerCentral A) :=
  monotone_of_succ_limit (α := (Ideal A)ᵒᵈ)
    (fun γ ↦ by
      change transfiniteLowerCentral A (γ + 1) ≤ transfiniteLowerCentral A γ
      rw [transfiniteLowerCentral_add_one]; exact idealCommutator_le_left _ _)
    (fun o ho β hβ ↦ by
      change transfiniteLowerCentral A o ≤ transfiniteLowerCentral A β
      rw [transfiniteLowerCentral_limit A ho]; exact sInf_le ⟨β, hβ, rfl⟩)

variable (A) in
/-- The **hypocenter** $\overline{\Gamma}(A)$ (`hypocenter A : Ideal A`) of $A$. -/
noncomputable def hypocenter : Ideal A :=
  sInf {I : Ideal A | ∃ α : Ordinal.{u}, I = transfiniteLowerCentral A α}

variable (A) in
theorem hypocenter_def :
    hypocenter A = sInf {I : Ideal A | ∃ α : Ordinal.{u}, I = transfiniteLowerCentral A α} := by
  rfl

/-- The hypocenter is contained in every term of the transfinite lower central series. -/
theorem hypocenter_le_transfiniteLowerCentral (α : Ordinal.{u}) :
    hypocenter A ≤ transfiniteLowerCentral A α := sInf_le ⟨α, rfl⟩

variable (A) in
/-- The hypocenter is attained at some ordinal $\alpha : \mathrm{Ordinal}.\{u\}$. -/
theorem exists_transfiniteLowerCentral_eq_hypocenter :
    ∃ α : Ordinal.{u}, transfiniteLowerCentral A α = hypocenter A := by
  obtain ⟨α, hα⟩ := Filter.eventuallyConst_atTop.mp
    (Ordinal.eventuallyConst_of_antitone (transfiniteLowerCentral_antitone (A := A)))
  refine ⟨α, le_antisymm (le_sInf ?_) (hypocenter_le_transfiniteLowerCentral α)⟩
  rintro _ ⟨β, rfl⟩
  exact (le_total α β).elim (fun h ↦ (hα β h).ge) (fun h ↦ transfiniteLowerCentral_antitone h)

end TransfiniteSeries

/-! ### 2. Transfinite Upper Central Series of a Group -/

section GroupTransfiniteUpperCentral

universe u

variable (G : Type u) [Group G]

private noncomputable def groupTransfiniteUpperCentralAux (α : Ordinal.{u}) :
    Σ' H : Subgroup G, H.Normal :=
  Ordinal.limitRecOn α ⟨⊥, inferInstance⟩
    (fun _ P ↦ have : P.1.Normal := P.2
      ⟨Subgroup.upperCentralSeriesStep P.1, by
        rw [Subgroup.upperCentralSeriesStep_eq_comap_center]; infer_instance⟩)
    (fun o _ f ↦ ⟨sSup {H : Subgroup G | ∃ β : Ordinal.{u}, ∃ hβ : β < o, H = (f β hβ).1},
      ⟨fun _ hn g ↦ by
        let 𝒮 : Set (Subgroup G) := {H | ∃ β : Ordinal.{u}, ∃ hβ : β < o, H = (f β hβ).1}
        have hle : sSup 𝒮 ≤ (sSup 𝒮).comap (MulAut.conj g).toMonoidHom :=
          sSup_le fun H ⟨β, hβ, hEq⟩ x hx ↦
            le_sSup (s := 𝒮) ⟨β, hβ, hEq⟩ ((hEq ▸ (f β hβ).2 : H.Normal).conj_mem x hx g)
        exact hle hn⟩⟩)

/-- The **transfinite upper central series** $Z_\alpha(G)$
(`groupTransfiniteUpperCentral G α : Subgroup G`) of a group $G$. -/
noncomputable def groupTransfiniteUpperCentral (α : Ordinal.{u}) : Subgroup G :=
  (groupTransfiniteUpperCentralAux G α).1

/-- Every term of `groupTransfiniteUpperCentral G` is normal in $G$. -/
scoped instance groupTransfiniteUpperCentral_normal (α : Ordinal.{u}) :
    (groupTransfiniteUpperCentral G α).Normal :=
  (groupTransfiniteUpperCentralAux G α).2

@[simp, grind =]
theorem groupTransfiniteUpperCentral_zero : groupTransfiniteUpperCentral G 0 = ⊥ := by
  unfold groupTransfiniteUpperCentral groupTransfiniteUpperCentralAux
  rw [Ordinal.limitRecOn_zero]

@[simp, grind =]
theorem groupTransfiniteUpperCentral_add_one (α : Ordinal.{u}) :
    groupTransfiniteUpperCentral G (α + 1) =
      Subgroup.upperCentralSeriesStep (groupTransfiniteUpperCentral G α) := by
  unfold groupTransfiniteUpperCentral groupTransfiniteUpperCentralAux
  rw [Ordinal.limitRecOn_add_one]

/-- Limit recurrence for `groupTransfiniteUpperCentral`. -/
theorem groupTransfiniteUpperCentral_limit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    groupTransfiniteUpperCentral G o =
      sSup {H : Subgroup G | ∃ β : Ordinal.{u}, β < o ∧ H = groupTransfiniteUpperCentral G β} := by
  unfold groupTransfiniteUpperCentral groupTransfiniteUpperCentralAux
  rw [Ordinal.limitRecOn_limit _ _ _ _ ho]; dsimp only; congr 1; ext H
  exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h⟩, fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h⟩⟩

@[simp, grind =]
theorem groupTransfiniteUpperCentral_natCast (n : ℕ) :
    groupTransfiniteUpperCentral G (n : Ordinal.{u}) = Subgroup.upperCentralSeries G n := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [Nat.cast_succ, groupTransfiniteUpperCentral_add_one]; ext x
    rw [Subgroup.mem_upperCentralSeriesStep, Subgroup.mem_upperCentralSeries_succ_iff, ih]

/-- Step inclusion $Z_\alpha(G) \le Z_{\alpha+1}(G)$. -/
theorem le_groupTransfiniteUpperCentral_add_one (α : Ordinal.{u}) :
    groupTransfiniteUpperCentral G α ≤ groupTransfiniteUpperCentral G (α + 1) := by
  rw [groupTransfiniteUpperCentral_add_one]; intro x hx y; rw [commutatorElement_def]
  have h1 : x * (y * x⁻¹ * y⁻¹) ∈ groupTransfiniteUpperCentral G α :=
    mul_mem hx ((groupTransfiniteUpperCentral_normal G α).conj_mem x⁻¹ (inv_mem hx) y)
  simpa only [mul_assoc] using h1

/-- Monotonicity of `groupTransfiniteUpperCentral G`. -/
theorem groupTransfiniteUpperCentral_mono : Monotone (groupTransfiniteUpperCentral G) :=
  monotone_of_succ_limit (le_groupTransfiniteUpperCentral_add_one G) fun o ho β hβ ↦ by
    rw [groupTransfiniteUpperCentral_limit G ho]; exact le_sSup ⟨β, hβ, rfl⟩

/-- Directed-union membership in `groupTransfiniteUpperCentral G o` at a limit ordinal `o`. -/
theorem mem_groupTransfiniteUpperCentral_limit_iff {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    {x : G} : x ∈ groupTransfiniteUpperCentral G o ↔
      ∃ β : Ordinal.{u}, β < o ∧ x ∈ groupTransfiniteUpperCentral G β := by
  rw [groupTransfiniteUpperCentral_limit G ho]
  have hdir : Directed (· ≤ ·)
      (fun β : {β : Ordinal.{u} // β < o} ↦ groupTransfiniteUpperCentral G β.1) :=
    fun ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦ ⟨⟨max β₁ β₂, max_lt h₁ h₂⟩,
      groupTransfiniteUpperCentral_mono G (le_max_left _ _),
      groupTransfiniteUpperCentral_mono G (le_max_right _ _)⟩
  have hset :
      sSup {H : Subgroup G | ∃ β : Ordinal.{u}, β < o ∧ H = groupTransfiniteUpperCentral G β} =
      ⨆ β : {β : Ordinal.{u} // β < o}, groupTransfiniteUpperCentral G β.1 := by
    refine le_antisymm (sSup_le fun _ ⟨β, hβ, hEq⟩ ↦ ?_)
      (iSup_le fun ⟨β, hβ⟩ ↦
        le_sSup (s := {H | ∃ b < o, H = groupTransfiniteUpperCentral G b}) ⟨β, hβ, rfl⟩)
    rw [hEq]
    exact le_iSup (fun b : {b : Ordinal.{u} // b < o} ↦ groupTransfiniteUpperCentral G b.1) ⟨β, hβ⟩
  rw [hset]
  have : Nonempty {β : Ordinal.{u} // β < o} :=
    Nonempty.intro (Subtype.mk (0 : Ordinal.{u}) ho.bot_lt)
  rw [Subgroup.mem_iSup_of_directed hdir]
  exact ⟨fun ⟨⟨β, hβ⟩, hx⟩ ↦ ⟨β, hβ, hx⟩, fun ⟨β, hβ, hx⟩ ↦ ⟨⟨β, hβ⟩, hx⟩⟩

/-- A group $G$ is **transfinitely hypercentral** (`IsTransfinitelyHypercentral G`) if its
transfinite upper central series reaches `⊤` at some ordinal $\alpha : \mathrm{Ordinal}.\{u\}$. -/
def IsTransfinitelyHypercentral : Prop :=
  ∃ α : Ordinal.{u}, groupTransfiniteUpperCentral G α = ⊤

theorem isTransfinitelyHypercentral_def :
    IsTransfinitelyHypercentral G =
      (∃ α : Ordinal.{u}, groupTransfiniteUpperCentral G α = ⊤) := by rfl

@[simp, grind =]
theorem isTransfinitelyHypercentral_iff :
    IsTransfinitelyHypercentral G ↔
      ∃ α : Ordinal.{u}, groupTransfiniteUpperCentral G α = ⊤ := Iff.rfl

end GroupTransfiniteUpperCentral

end Papers.arxiv_2310_07474
