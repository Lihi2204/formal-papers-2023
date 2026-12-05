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

public import Papers.arxiv_2310_07474.CentralNilpotency
public import Papers.arxiv_2310_07474.LocalCentralNilpotency

/-!
# Serial, Ascendant, Descendant, and Subideal Subbraces

First half of Section 4.2 (`\label{sec:index}`, L667–738) of arXiv:2310.07474:
`IsIdealIn`; Definition `\label{asc}`/`\label{desc}` (serial, ascendant, descendant, subideal
subbraces and lengths/defect); ideal closure series (L688); Lemma (L695–705); Lemma
`\label{annihilatorascendant}` and Remark `\label{potenziare}` (L713–737).

Erratum: `main.tex` L688 writes $C^{B,0} := C$ instead of $B$; `idealClosureSeries` starts at `⊤`.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

universe u

/-! ### 1. The Ideal-in-Subbrace Relation -/

section General
variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- `IsIdealIn D E` means that $D \le E$ and $D$ is an ideal of the subbrace $E$. -/
def IsIdealIn (D E : Subbrace A) : Prop := D ≤ E ∧ (D.comap E.subtype).IsIdeal
@[simp, grind =] theorem isIdealIn_iff {D E : Subbrace A} :
    IsIdealIn D E ↔ D ≤ E ∧ (D.comap E.subtype).IsIdeal := Iff.rfl
/-- Elementwise characterization of `IsIdealIn D E`. -/
theorem isIdealIn_iff_mem {D E : Subbrace A} :
    IsIdealIn D E ↔ D ≤ E ∧ (∀ d ∈ D, ∀ e ∈ E, e + d + -e ∈ D) ∧
      (∀ e ∈ E, ∀ d ∈ D, lambdaFun e d ∈ D) ∧ (∀ d ∈ D, ∀ e ∈ E, star d e ∈ D) := by
  rw [isIdealIn_iff, Subbrace.isIdeal_iff_star_mem, Subbrace.isStrongLeftIdeal_iff,
    Subbrace.isLeftIdeal_iff]
  exact and_congr_right fun hDE ↦
    ⟨fun ⟨⟨hl, hn⟩, hs⟩ ↦ ⟨fun d hd e he ↦ hn.conj_mem ⟨d, hDE hd⟩ hd ⟨e, he⟩,
      fun e he d hd ↦ hl ⟨e, he⟩ ⟨d, hDE hd⟩ hd, fun d hd e he ↦ hs ⟨d, hDE hd⟩ hd ⟨e, he⟩⟩,
    fun ⟨hc, hl, hs⟩ ↦ ⟨⟨fun e d hd ↦ hl e.1 e.2 d.1 hd, ⟨fun d hd e ↦ hc d.1 hd e.1 e.2⟩⟩,
      fun d hd e ↦ hs d.1 hd e.1 e.2⟩⟩
/-- `IsIdealIn D ⊤` is equivalent to `D.IsIdeal`. -/
theorem isIdealIn_top_iff {D : Subbrace A} : IsIdealIn D ⊤ ↔ D.IsIdeal := by
  rw [isIdealIn_iff_mem, Subbrace.isIdeal_iff_star_mem, Subbrace.isStrongLeftIdeal_iff,
    Subbrace.isLeftIdeal_iff]
  exact ⟨fun ⟨_, hc, hl, hs⟩ ↦ ⟨⟨fun a x hx ↦ hl a trivial x hx, ⟨fun n hn g ↦ hc n hn g trivial⟩⟩,
      fun u hu a ↦ hs u hu a trivial⟩,
    fun ⟨⟨hl, hn⟩, hs⟩ ↦ ⟨le_top, fun d hd e _ ↦ hn.conj_mem d hd e, fun e _ ↦ hl e,
      fun d hd e _ ↦ hs d hd e⟩⟩
/-- Every subbrace is an ideal of itself. -/
theorem isIdealIn_self (D : Subbrace A) : IsIdealIn D D :=
  isIdealIn_iff_mem.mpr ⟨le_rfl, fun _ hd _ he ↦ D.add_mem' (D.add_mem' he hd) (D.neg_mem' he),
    fun _ he _ hd ↦ D.lambdaFun_mem he hd, fun _ hd _ he ↦ D.star_mem hd he⟩
/-- If $D$ is an ideal of $E$ and $D \le F \le E$, then $D$ is an ideal of $F$. -/
theorem IsIdealIn.of_le {D E F : Subbrace A} (hDE : IsIdealIn D E) (hDF : D ≤ F) (hFE : F ≤ E) :
    IsIdealIn D F :=
  let ⟨_, hc, hl, hs⟩ := isIdealIn_iff_mem.mp hDE
  isIdealIn_iff_mem.mpr ⟨hDF, fun _ hd _ he ↦ hc _ hd _ (hFE he),
    fun _ he _ hd ↦ hl _ (hFE he) _ hd, fun _ hd _ he ↦ hs _ hd _ (hFE he)⟩
/-- Ideals of a subbrace are preserved under preimage along any homomorphism. -/
theorem IsIdealIn.comap {D E : Subbrace B} (hDE : IsIdealIn D E) (f : SkewLeftBraceHom A B) :
    IsIdealIn (D.comap f) (E.comap f) :=
  let ⟨hleq, hc, hl, hs⟩ := isIdealIn_iff_mem.mp hDE
  isIdealIn_iff_mem.mpr ⟨fun _ hx ↦ hleq hx,
    fun d hd e he ↦ by simpa [f.map_add, f.map_neg] using hc _ hd _ he,
    fun e he d hd ↦ by simpa [f.map_lambdaFun] using hl _ he _ hd,
    fun d hd e he ↦ by simpa [f.map_star] using hs _ hd _ he⟩
/-- Ideals of a subbrace are preserved under intersection with another subbrace. -/
theorem IsIdealIn.inf_right {D E F : Subbrace A} (hDE : IsIdealIn D E) :
    IsIdealIn (D ⊓ F) (E ⊓ F) :=
  let ⟨hleq, hc, hl, hs⟩ := isIdealIn_iff_mem.mp hDE
  isIdealIn_iff_mem.mpr ⟨inf_le_inf_right F hleq,
    fun _ hd _ he ↦ ⟨hc _ hd.1 _ he.1, F.add_mem' (F.add_mem' he.2 hd.2) (F.neg_mem' he.2)⟩,
    fun _ he _ hd ↦ ⟨hl _ he.1 _ hd.1, F.lambdaFun_mem he.2 hd.2⟩,
    fun _ hd _ he ↦ ⟨hs _ hd.1 _ he.1, F.star_mem hd.2 he.2⟩⟩
/-- Ideals of a subbrace are preserved under image along any homomorphism. -/
theorem IsIdealIn.map {D E : Subbrace A} (hDE : IsIdealIn D E) (f : SkewLeftBraceHom A B) :
    IsIdealIn (D.map f) (E.map f) :=
  let ⟨hleq, hc, hl, hs⟩ := isIdealIn_iff_mem.mp hDE
  isIdealIn_iff_mem.mpr ⟨fun _ ⟨a, ha, e⟩ ↦ ⟨a, hleq ha, e⟩,
    fun _ ⟨d, hd, e₁⟩ _ ⟨e, he, e₂⟩ ↦ e₁ ▸ e₂ ▸
      ⟨e + d + -e, hc d hd e he, by rw [f.map_add, f.map_add, f.map_neg]⟩,
    fun _ ⟨e, he, e₁⟩ _ ⟨d, hd, e₂⟩ ↦ e₁ ▸ e₂ ▸ ⟨lambdaFun e d, hl e he d hd, f.map_lambdaFun e d⟩,
    fun _ ⟨d, hd, e₁⟩ _ ⟨e, he, e₂⟩ ↦ e₁ ▸ e₂ ▸ ⟨star d e, hs d hd e he, f.map_star d e⟩⟩

/-- If $J / I \le \zeta(A / I)$, then $C + I \trianglelefteq C + J$. -/
theorem isIdealIn_supIdeal_of_isCFactor (C : Subbrace A) {I J : Ideal A}
    (hIJ : Ideal.IsCFactor J I) : IsIdealIn (C.supIdeal I) (C.supIdeal J) := by
  have hcom : idealCommutator J ⊤ ≤ I := (Ideal.isCFactor_iff_idealCommutator_top_le.mp hIJ).2
  have hsup : ∀ {K : Ideal A} {x}, x ∈ C.supIdeal K ↔ ∃ c ∈ C, ∃ u ∈ K, c + u = x := fun {K x} ↦ by
    rw [Subbrace.mem_supIdeal, AddSubgroup.mem_sup_of_normal_right]; rfl
  let S := C.toAddSubgroup ⊔ I.toAddSubgroup
  have inL {x} (hx : x ∈ C) : x ∈ S := AddSubgroup.mem_sup_left hx
  have inR {x} (hx : x ∈ I) : x ∈ S := AddSubgroup.mem_sup_right hx
  refine isIdealIn_iff_mem.mpr ⟨fun _ hx ↦ (sup_le_sup_left
    (show I.toAddSubgroup ≤ J.toAddSubgroup from hIJ.le) C.toAddSubgroup) hx,
    fun _ hx _ hy ↦ ?_, fun _ hy _ hx ↦ ?_, fun _ hx _ hy ↦ ?_⟩
  · obtain ⟨c, hc, u, hu, rfl⟩ := hsup.mp hx; obtain ⟨d, hd, v, hv, rfl⟩ := hsup.mp hy
    rw [Subbrace.mem_supIdeal, show (d + v) + (c + u) + -(d + v) = (d + c + -d) +
      (d + (-c + (v + c - v - c) + c) + -d + ((d + v) + u + -(d + v))) by
      simp [sub_eq_add_neg, add_assoc]]
    exact S.add_mem (inL (C.add_mem' (C.add_mem' hd hc) (C.neg_mem' hd))) (inR (I.add_mem'
      (I.add_conj_mem ((by simp : -c + (v + c - v - c) + c = (-c) + (v + c - v - c) + -(-c)) ▸
        I.add_conj_mem (hcom (addComm_mem_idealCommutator hv (Ideal.mem_top c))) (-c)) d)
      (I.add_conj_mem hu (d + v))))
  · obtain ⟨c, hc, u, hu, rfl⟩ := hsup.mp hx; obtain ⟨d, hd, v, hv, rfl⟩ := hsup.mp hy
    rw [Subbrace.mem_supIdeal, lambdaFun_add, add_eq_mul_lambdaFun_inv d v, lambdaFun_mul,
      lambdaFun_eq_star_add (lambdaFun d⁻¹ v) c, lambdaFun_add]
    exact S.add_mem (S.add_mem (inR (I.lambdaFun_mem d (hcom
      (star_mem_idealCommutator_left (J.lambdaFun_mem d⁻¹ hv) (Ideal.mem_top c)))))
      (inL (C.lambdaFun_mem hd hc))) (inR (I.lambdaFun_mem _ hu))
  · obtain ⟨c, hc, u, hu, rfl⟩ := hsup.mp hx; obtain ⟨d, hd, v, hv, rfl⟩ := hsup.mp hy
    rw [Subbrace.mem_supIdeal, add_eq_mul_lambdaFun_inv c u, mul_star, star_add c d v,
      sub_eq_add_neg]
    have hs1 : star (lambdaFun c⁻¹ u) (d + v) ∈ I :=
      I.star_mem_right (I.lambdaFun_mem c⁻¹ hu) (d + v)
    exact S.add_mem (S.add_mem (inR (I.star_mem_left c hs1)) (inR hs1)) (S.add_mem (S.add_mem
      (inL (C.add_mem' (C.star_mem hc hd) hd)) (inR (hcom (star_mem_idealCommutator_right hv
        (Ideal.mem_top c))))) (inL (C.neg_mem' hd)))
/-- If $L$ is a left ideal and $I$ is an ideal, then `L.supIdeal I` is a left ideal. -/
theorem isLeftIdeal_supIdeal {L : Subbrace A} (hL : L.IsLeftIdeal) (I : Ideal A) :
    (L.supIdeal I).IsLeftIdeal := fun a _ hx ↦ by
  obtain ⟨l, hl, u, hu, rfl⟩ := (AddSubgroup.mem_sup_of_normal_right (s := L.toAddSubgroup)).mp hx
  rw [Subbrace.mem_supIdeal, lambdaFun_add]
  exact (L.toAddSubgroup ⊔ I.toAddSubgroup).add_mem
    (AddSubgroup.mem_sup_left (hL a l hl)) (AddSubgroup.mem_sup_right (I.lambdaFun_mem a hu))
/-- If $L$ is a strong left ideal and $I$ an ideal, then `L.supIdeal I` is a strong left ideal. -/
theorem isStrongLeftIdeal_supIdeal {L : Subbrace A} (hL : L.IsStrongLeftIdeal) (I : Ideal A) :
    (L.supIdeal I).IsStrongLeftIdeal :=
  ⟨isLeftIdeal_supIdeal hL.isLeftIdeal I, ⟨fun _ hn g ↦ by
    obtain ⟨l, hl, u, hu, rfl⟩ := (AddSubgroup.mem_sup_of_normal_right (s := L.toAddSubgroup)).mp hn
    rw [Subbrace.mem_toAddSubgroup, Subbrace.mem_supIdeal,
      (by simp [add_assoc] : g + (l + u) + -g = (g + l + -g) + (g + u + -g))]
    exact (L.toAddSubgroup ⊔ I.toAddSubgroup).add_mem
      (AddSubgroup.mem_sup_left (hL.addNormal.conj_mem l hl g))
      (AddSubgroup.mem_sup_right (I.add_conj_mem hu g))⟩⟩

/-! ### 2. Definition: Serial, Ascendant, Descendant, Subideal -/

/-- A complete **serial chain** connecting a subbrace $C$ to $A$. -/
def IsSerialChain (C : Subbrace A) (𝒞 : Set (Subbrace A)) : Prop :=
  IsChain (· ≤ ·) 𝒞 ∧ (∀ T ⊆ 𝒞, T.Nonempty → sSup T ∈ 𝒞 ∧ sInf T ∈ 𝒞) ∧
    C ∈ 𝒞 ∧ ⊤ ∈ 𝒞 ∧ (∀ S ∈ 𝒞, C ≤ S) ∧ ∀ D E, IsConsecutive 𝒞 D E → IsIdealIn D E
@[simp, grind =] theorem isSerialChain_iff {C : Subbrace A} {𝒞 : Set (Subbrace A)} :
    IsSerialChain C 𝒞 ↔ IsChain (· ≤ ·) 𝒞 ∧ (∀ T ⊆ 𝒞, T.Nonempty → sSup T ∈ 𝒞 ∧ sInf T ∈ 𝒞) ∧
      C ∈ 𝒞 ∧ ⊤ ∈ 𝒞 ∧ (∀ S ∈ 𝒞, C ≤ S) ∧ ∀ D E, IsConsecutive 𝒞 D E → IsIdealIn D E := Iff.rfl
/-- A subbrace $C$ is **serial** in $A$ if it is connected to $A$ by a complete serial chain. -/
def IsSerial (C : Subbrace A) : Prop := ∃ 𝒞, IsSerialChain C 𝒞
@[simp, grind =] theorem isSerial_iff {C : Subbrace A} :
    IsSerial C ↔ ∃ 𝒞, IsSerialChain C 𝒞 := Iff.rfl
/-- A subbrace $C$ is **subideal** in $A$ if it is connected to $A$ by a finite ideal chain. -/
def IsSubideal (C : Subbrace A) : Prop :=
  ∃ (n : ℕ) (f : Fin (n + 1) → Subbrace A),
    f 0 = C ∧ f (Fin.last n) = ⊤ ∧ ∀ i : Fin n, IsIdealIn (f i.castSucc) (f i.succ)
@[simp, grind =] theorem isSubideal_iff {C : Subbrace A} :
    IsSubideal C ↔ ∃ (n : ℕ) (f : Fin (n + 1) → Subbrace A),
      f 0 = C ∧ f (Fin.last n) = ⊤ ∧ ∀ i : Fin n, IsIdealIn (f i.castSucc) (f i.succ) := Iff.rfl
/-- The **subideal defect** of $C$ in $A$. -/
noncomputable def subidealDefect (C : Subbrace A) : ℕ :=
  sInf {n | ∃ f : Fin (n + 1) → Subbrace A,
    f 0 = C ∧ f (Fin.last n) = ⊤ ∧ ∀ i : Fin n, IsIdealIn (f i.castSucc) (f i.succ)}
theorem subidealDefect_def (C : Subbrace A) :
    subidealDefect C = sInf {n | ∃ f : Fin (n + 1) → Subbrace A,
      f 0 = C ∧ f (Fin.last n) = ⊤ ∧ ∀ i : Fin n, IsIdealIn (f i.castSucc) (f i.succ)} := by rfl
/-- The ideal closure $C^D$ of $C$ in $D$ (intended for $C \le D$), as a subbrace of $A$. -/
def idealClosureIn (C D : Subbrace A) : Subbrace A :=
  (Ideal.closure ((C.comap D.subtype : Subbrace D) : Set D)).toSubbrace.map D.subtype
theorem idealClosureIn_def (C D : Subbrace A) : idealClosureIn C D =
    (Ideal.closure ((C.comap D.subtype : Subbrace D) : Set D)).toSubbrace.map D.subtype := by rfl
/-- $C \le C^D$ whenever $C \le D$. -/
theorem le_idealClosureIn {C D : Subbrace A} (hCD : C ≤ D) : C ≤ idealClosureIn C D := fun x hx ↦
  ⟨⟨x, hCD hx⟩, Ideal.subset_closure hx, rfl⟩
/-- $C^D$ is an ideal of $D$. -/
theorem isIdealIn_idealClosureIn (C D : Subbrace A) : IsIdealIn (idealClosureIn C D) D :=
  isIdealIn_iff_mem.mpr ⟨fun _ ⟨x, _, e⟩ ↦ e ▸ x.2,
    fun _ ⟨x, hx, e⟩ a ha ↦ e ▸ ⟨⟨a, ha⟩ + x + -⟨a, ha⟩, Ideal.add_conj_mem hx ⟨a, ha⟩, rfl⟩,
    fun a ha _ ⟨x, hx, e⟩ ↦ e ▸ ⟨lambdaFun ⟨a, ha⟩ x, Ideal.lambdaFun_mem ⟨a, ha⟩ hx, rfl⟩,
    fun _ ⟨x, hx, e⟩ a ha ↦ e ▸ ⟨star x ⟨a, ha⟩, Ideal.star_mem_right hx ⟨a, ha⟩, rfl⟩⟩
/-- Minimality of $C^D$: if $C \le E \trianglelefteq D$, then $C^D \le E$. -/
theorem idealClosureIn_le {C D E : Subbrace A} (hCE : C ≤ E) (hED : IsIdealIn E D) :
    idealClosureIn C D ≤ E := fun _ ⟨_, hx, e⟩ ↦ e ▸
  (Ideal.closure_le (I := Ideal.ofSubbrace (E.comap D.subtype) hED.2).mpr fun _ hy ↦ hCE hy) hx
/-- Monotonicity of $C^D$ in $D$: if $C \le D_1 \le D_2$, then $C^{D_1} \le C^{D_2}$. -/
theorem idealClosureIn_mono_right {C D₁ D₂ : Subbrace A} (hCD₁ : C ≤ D₁) (hD : D₁ ≤ D₂) :
    idealClosureIn C D₁ ≤ idealClosureIn C D₂ :=
  let ⟨_, hc, hl, hs⟩ := isIdealIn_iff_mem.mp ((isIdealIn_idealClosureIn C D₂).inf_right (F := D₁))
  (idealClosureIn_le (le_inf (le_idealClosureIn (hCD₁.trans hD)) hCD₁) (isIdealIn_iff_mem.mpr
    ⟨inf_le_right, fun _ hd _ he ↦ hc _ hd _ ⟨hD he, he⟩, fun _ he _ hd ↦ hl _ ⟨hD he, he⟩ _ hd,
      fun _ hd _ he ↦ hs _ hd _ ⟨hD he, he⟩⟩)).trans inf_le_left
/-- `idealClosureIn C ⊤` coincides with `(Ideal.closure (C : Set A)).toSubbrace`. -/
theorem idealClosureIn_top (C : Subbrace A) :
    idealClosureIn C ⊤ = (Ideal.closure (C : Set A)).toSubbrace :=
  le_antisymm (idealClosureIn_le (fun _ hx ↦ Ideal.subset_closure hx)
      (isIdealIn_top_iff.mpr (Ideal.closure (C : Set A)).isIdeal_toSubbrace))
    (Ideal.closure_le (I := Ideal.ofSubbrace (idealClosureIn C ⊤)
      (isIdealIn_top_iff.mp (isIdealIn_idealClosureIn C ⊤))).mpr (le_idealClosureIn le_top))

end General

section OrdinalTheory
variable {A : Type u} [SkewLeftBrace A]

/-- An **ascending subbrace chain** of length $\mu : \mathrm{Ordinal}.\{u\}$ from $C$ to $\top$. -/
def IsAscendingSubbraceChain (C : Subbrace A) (μ : Ordinal.{u})
    (f : Ordinal.{u} → Subbrace A) : Prop :=
  Monotone f ∧ f 0 = C ∧ f μ = ⊤ ∧ (∀ α < μ, IsIdealIn (f α) (f (α + 1))) ∧
    (∀ o ≤ μ, Order.IsSuccLimit o → f o = ⨆ α < o, f α)
@[simp, grind =] theorem isAscendingSubbraceChain_iff {C : Subbrace A} {μ : Ordinal.{u}}
    {f : Ordinal.{u} → Subbrace A} :
    IsAscendingSubbraceChain C μ f ↔ Monotone f ∧ f 0 = C ∧ f μ = ⊤ ∧
      (∀ α < μ, IsIdealIn (f α) (f (α + 1))) ∧
      (∀ o ≤ μ, Order.IsSuccLimit o → f o = ⨆ α < o, f α) := Iff.rfl
/-- A subbrace $C$ is **ascendant** in $A$ if it admits an ascending subbrace chain to $\top$. -/
def IsAscendant (C : Subbrace A) : Prop := ∃ μ f, IsAscendingSubbraceChain C μ f
@[simp, grind =] theorem isAscendant_iff {C : Subbrace A} :
    IsAscendant C ↔ ∃ μ f, IsAscendingSubbraceChain C μ f := Iff.rfl
/-- The **ascendant length** of a subbrace $C$ in $A$. -/
noncomputable def ascendantLength (C : Subbrace A) : Ordinal.{u} :=
  sInf {μ | ∃ f, IsAscendingSubbraceChain C μ f}
theorem ascendantLength_def (C : Subbrace A) :
    ascendantLength C = sInf {μ | ∃ f, IsAscendingSubbraceChain C μ f} := by rfl
/-- A **descending subbrace chain** of length $\mu : \mathrm{Ordinal}.\{u\}$ from $\top$ to $C$. -/
def IsDescendingSubbraceChain (C : Subbrace A) (μ : Ordinal.{u})
    (f : Ordinal.{u} → Subbrace A) : Prop :=
  Antitone f ∧ f 0 = ⊤ ∧ f μ = C ∧ (∀ α < μ, IsIdealIn (f (α + 1)) (f α)) ∧
    (∀ o ≤ μ, Order.IsSuccLimit o → f o = ⨅ α < o, f α)
@[simp, grind =] theorem isDescendingSubbraceChain_iff {C : Subbrace A} {μ : Ordinal.{u}}
    {f : Ordinal.{u} → Subbrace A} :
    IsDescendingSubbraceChain C μ f ↔ Antitone f ∧ f 0 = ⊤ ∧ f μ = C ∧
      (∀ α < μ, IsIdealIn (f (α + 1)) (f α)) ∧
      (∀ o ≤ μ, Order.IsSuccLimit o → f o = ⨅ α < o, f α) := Iff.rfl
/-- A subbrace $C$ is **descendant** in $A$ if it admits a descending subbrace chain. -/
def IsDescendant (C : Subbrace A) : Prop := ∃ μ f, IsDescendingSubbraceChain C μ f
@[simp, grind =] theorem isDescendant_iff {C : Subbrace A} :
    IsDescendant C ↔ ∃ μ f, IsDescendingSubbraceChain C μ f := Iff.rfl
/-- The **descendant length** of a subbrace $C$ in $A$. -/
noncomputable def descendantLength (C : Subbrace A) : Ordinal.{u} :=
  sInf {μ | ∃ f, IsDescendingSubbraceChain C μ f}
theorem descendantLength_def (C : Subbrace A) :
    descendantLength C = sInf {μ | ∃ f, IsDescendingSubbraceChain C μ f} := by rfl

/-! ### 3. The Ideal Closure Series (line 688) -/

private lemma antitone_of_succ_limit {α : Type*} [CompleteLattice α] {f : Ordinal.{u} → α}
    (hsucc : ∀ γ, f (γ + 1) ≤ f γ) (hlim : ∀ o, Order.IsSuccLimit o → ∀ β < o, f o ≤ f β) :
    Antitone f := fun a b hab ↦ by
  induction b using WellFoundedLT.induction generalizing a with
  | ind b ih =>
    exact (eq_or_lt_of_le hab).elim (· ▸ le_rfl) fun hlt ↦
      Ordinal.limitRecOn b (motive := fun b ↦ (∀ c < b, ∀ d ≤ c, f c ≤ f d) → a < b → f b ≤ f a)
        (fun _ h0 ↦ (not_lt_bot h0).elim)
        (fun c _ h hc ↦ (hsucc c).trans (h c (Order.lt_succ c) a (Order.lt_add_one_iff.mp hc)))
        (fun o ho _ _ hao ↦ hlim o ho a hao) ih hlt

/-- The **ideal closure series** $\{C^{A,\alpha}\}_{\alpha \in \mathrm{Ord}}$ of $C$ in $A$:
$C^{A,0} = \top$, $C^{A,\alpha+1} = C^{C^{A,\alpha}}$, and
$C^{A,\lambda} = \bigcap_{\alpha < \lambda} C^{A,\alpha}$ at limit ordinals $\lambda$. -/
noncomputable def idealClosureSeries (C : Subbrace A) (α : Ordinal.{u}) : Subbrace A :=
  Ordinal.limitRecOn α (⊤ : Subbrace A) (fun _ D ↦ idealClosureIn C D)
    (fun o _ f ↦ ⨅ β : {β : Ordinal.{u} // β < o}, f β.1 β.2)
@[simp, grind =] theorem idealClosureSeries_zero (C : Subbrace A) : idealClosureSeries C 0 = ⊤ :=
  Ordinal.limitRecOn_zero _ _ _
@[simp, grind =] theorem idealClosureSeries_add_one (C : Subbrace A) (α : Ordinal.{u}) :
    idealClosureSeries C (α + 1) = idealClosureIn C (idealClosureSeries C α) :=
  Ordinal.limitRecOn_add_one _ _ _ _
/-- Limit recurrence for `idealClosureSeries`. -/
theorem idealClosureSeries_limit (C : Subbrace A) {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    idealClosureSeries C o = ⨅ β < o, idealClosureSeries C β := by
  unfold idealClosureSeries; rw [Ordinal.limitRecOn_limit _ _ _ _ ho]
  exact le_antisymm (le_iInf₂ fun β hβ ↦ iInf_le (fun γ : {γ : Ordinal.{u} // γ < o} ↦ _) ⟨β, hβ⟩)
    (le_iInf fun ⟨β, hβ⟩ ↦ iInf₂_le β hβ)
/-- $C^{A,1} = C^A$, the ideal closure of $C$ in $A$. -/
@[simp, grind =] theorem idealClosureSeries_one (C : Subbrace A) :
    idealClosureSeries C 1 = (Ideal.closure (C : Set A)).toSubbrace := by
  rw [show (1 : Ordinal.{u}) = 0 + 1 by simp, idealClosureSeries_add_one, idealClosureSeries_zero,
    idealClosureIn_top]
/-- Every term of `idealClosureSeries C` contains $C$. -/
theorem le_idealClosureSeries (C : Subbrace A) (α : Ordinal.{u}) : C ≤ idealClosureSeries C α :=
  Ordinal.limitRecOn α (motive := fun α ↦ C ≤ idealClosureSeries C α)
    (idealClosureSeries_zero C ▸ le_top)
    (fun _ ih ↦ idealClosureSeries_add_one C _ ▸ le_idealClosureIn ih)
    (fun _ ho ih ↦ idealClosureSeries_limit C ho ▸ le_iInf₂ fun β hβ ↦ ih β hβ)
/-- Consecutive terms satisfy $C^{A,\alpha+1} \trianglelefteq C^{A,\alpha}$. -/
theorem isIdealIn_idealClosureSeries_add_one (C : Subbrace A) (α : Ordinal.{u}) :
    IsIdealIn (idealClosureSeries C (α + 1)) (idealClosureSeries C α) :=
  idealClosureSeries_add_one C α ▸ isIdealIn_idealClosureIn C (idealClosureSeries C α)
/-- `idealClosureSeries C` is antitone. -/
theorem idealClosureSeries_antitone (C : Subbrace A) : Antitone (idealClosureSeries C) :=
  antitone_of_succ_limit (fun γ ↦ (isIdealIn_idealClosureSeries_add_one C γ).1)
    fun _ ho β hβ ↦ idealClosureSeries_limit C ho ▸ iInf₂_le β hβ
/-- Minimality of the ideal closure series along any descending subbrace chain. -/
theorem idealClosureSeries_le_of_isDescending {C : Subbrace A} {μ : Ordinal.{u}}
    {f : Ordinal.{u} → Subbrace A} (hf : IsDescendingSubbraceChain C μ f) :
    ∀ α ≤ μ, idealClosureSeries C α ≤ f α := fun α hα ↦
  Ordinal.limitRecOn α (motive := fun α ↦ α ≤ μ → idealClosureSeries C α ≤ f α)
    (fun _ ↦ by rw [idealClosureSeries_zero, hf.2.1])
    (fun β ih hβ1 ↦ have hβ : β < μ := lt_of_lt_of_le (Order.lt_succ β) hβ1
      idealClosureSeries_add_one C β ▸ (idealClosureIn_mono_right (le_idealClosureSeries C β)
        (ih hβ.le)).trans (idealClosureIn_le (hf.2.2.1 ▸ hf.1 hβ1) (hf.2.2.2.1 β hβ)))
    (fun o ho ih hoμ ↦ by
      rw [idealClosureSeries_limit C ho, hf.2.2.2.2 o hoμ ho]
      exact le_iInf₂ fun β hβ ↦ (iInf₂_le β hβ).trans (ih β hβ (hβ.le.trans hoμ))) hα
/-- For any ordinal $\mu$, $C$ admits a descending chain of length $\mu$ iff $C^{A,\mu} = C$. -/
theorem exists_isDescendingSubbraceChain_iff (C : Subbrace A) (μ : Ordinal.{u}) :
    (∃ f, IsDescendingSubbraceChain C μ f) ↔ idealClosureSeries C μ = C :=
  ⟨fun ⟨_, hf⟩ ↦ le_antisymm (hf.2.2.1 ▸ idealClosureSeries_le_of_isDescending hf μ le_rfl)
      (le_idealClosureSeries C μ),
    fun hμ ↦ ⟨idealClosureSeries C, idealClosureSeries_antitone C, idealClosureSeries_zero C, hμ,
      fun α _ ↦ isIdealIn_idealClosureSeries_add_one C α,
      fun _ _ ho ↦ idealClosureSeries_limit C ho⟩⟩
/-- **Ideal closure characterization of descendant subbraces (line 688)**. -/
theorem isDescendant_iff_exists_idealClosureSeries (C : Subbrace A) :
    IsDescendant C ↔ ∃ μ : Ordinal.{u}, idealClosureSeries C μ = C :=
  isDescendant_iff.trans (exists_congr (exists_isDescendingSubbraceChain_iff C))
/-- **Descendant length characterization (line 688)**. -/
theorem descendantLength_eq_sInf_idealClosureSeries (C : Subbrace A) :
    descendantLength C = sInf {μ : Ordinal.{u} | idealClosureSeries C μ = C} := by
  rw [descendantLength_def]; congr 1; ext μ; exact exists_isDescendingSubbraceChain_iff C μ

/-- $C$ admits a finite subideal chain of length $n$ iff $C^{A,n} = C$. -/
theorem exists_fin_subideal_chain_iff (C : Subbrace A) (n : ℕ) :
    (∃ f : Fin (n + 1) → Subbrace A,
      f 0 = C ∧ f (Fin.last n) = ⊤ ∧ ∀ i : Fin n, IsIdealIn (f i.castSucc) (f i.succ)) ↔
      idealClosureSeries C (n : Ordinal.{u}) = C := by
  refine ⟨fun ⟨f, h0, hlast, hstep⟩ ↦ ?_, fun hn ↦
    ⟨fun j ↦ idealClosureSeries C ((n - j.1 : ℕ) : Ordinal.{u}), by simpa using hn, by simp,
      fun i ↦ by
        dsimp only; rw [show ((n - i.castSucc.1 : ℕ) : Ordinal.{u}) =
          ((n - i.succ.1 : ℕ) : Ordinal.{u}) + 1 by rw [← Nat.cast_succ]; congr 1; simp; omega]
        exact isIdealIn_idealClosureSeries_add_one C _⟩⟩
  have hCle : ∀ j : Fin (n + 1), C ≤ f j := fun ⟨m, _⟩ ↦ by
    induction m with
    | zero => exact h0.symm.le
    | succ m ih => exact (ih (by omega)).trans (hstep ⟨m, by omega⟩).1
  have hle : ∀ k ≤ n, idealClosureSeries C (k : Ordinal.{u}) ≤ f ⟨n - k, by omega⟩ := fun k ↦ by
    induction k with
    | zero => intro _; rw [Nat.cast_zero, idealClosureSeries_zero,
        show (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n by ext; simp, hlast]
    | succ k ih =>
      intro hk; rw [Nat.cast_succ, idealClosureSeries_add_one]
      have hsucc : (⟨n - (k + 1), by omega⟩ : Fin n).succ = ⟨n - k, by omega⟩ := by
        ext; simp; omega
      exact (idealClosureIn_mono_right (le_idealClosureSeries C k) (ih (by omega))).trans
        (idealClosureIn_le (hCle ⟨n - (k + 1), by omega⟩) (hsucc ▸ hstep ⟨n - (k + 1), by omega⟩))
  exact le_antisymm ((hle n le_rfl).trans_eq <|
    (congrArg f (Fin.ext (by simp) : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0)).trans h0)
    (le_idealClosureSeries C n)
/-- **Ideal closure characterization of subideal subbraces (line 688)**. -/
theorem isSubideal_iff_exists_idealClosureSeries_nat (C : Subbrace A) :
    IsSubideal C ↔ ∃ n : ℕ, idealClosureSeries C (n : Ordinal.{u}) = C :=
  isSubideal_iff.trans (exists_congr (exists_fin_subideal_chain_iff C))
/-- **Subideal defect characterization (line 688)**. -/
theorem subidealDefect_eq_sInf_idealClosureSeries (C : Subbrace A) :
    subidealDefect C = sInf {n : ℕ | idealClosureSeries C (n : Ordinal.{u}) = C} := by
  rw [subidealDefect_def]; congr 1; ext n; exact exists_fin_subideal_chain_iff C n
/-- In a subideal subbrace $C$, `idealClosureSeries C (subidealDefect C) = C`. -/
theorem idealClosureSeries_subidealDefect (C : Subbrace A) (hC : IsSubideal C) :
    idealClosureSeries C (subidealDefect C : Ordinal.{u}) = C :=
  subidealDefect_eq_sInf_idealClosureSeries C ▸
    Nat.sInf_mem (s := {n : ℕ | idealClosureSeries C (n : Ordinal.{u}) = C})
      ((isSubideal_iff_exists_idealClosureSeries_nat C).mp hC)
/-- Minimality of `subidealDefect C`. -/
theorem subidealDefect_le_of_idealClosureSeries_eq {C : Subbrace A} {n : ℕ}
    (hn : idealClosureSeries C (n : Ordinal.{u}) = C) : subidealDefect C ≤ n :=
  subidealDefect_eq_sInf_idealClosureSeries C ▸ Nat.sInf_le hn

/-! ### 4. Basic Properties of Subideal, Ascendant, Descendant, and Serial Subbraces (L695–705) -/

private lemma mem_sSup_chain_subbrace {B : Type*} [SkewLeftBrace B] {𝒮 : Set (Subbrace B)}
    (hch : IsChain (· ≤ ·) 𝒮) (hne : 𝒮.Nonempty) {a : B} : a ∈ sSup 𝒮 ↔ ∃ K ∈ 𝒮, a ∈ K :=
  let U : Subbrace B :=
    { carrier := {x : B | ∃ K ∈ 𝒮, x ∈ K}, zero_mem' := hne.elim fun K hK ↦ ⟨K, hK, zero_mem K⟩
      add_mem' := fun ⟨K₁, h₁, ha⟩ ⟨K₂, h₂, hb⟩ ↦ (hch.total h₁ h₂).elim
        (fun h ↦ ⟨K₂, h₂, add_mem (h ha) hb⟩) (fun h ↦ ⟨K₁, h₁, add_mem ha (h hb)⟩)
      neg_mem' := fun ⟨K, hK, ha⟩ ↦ ⟨K, hK, neg_mem ha⟩
      mul_mem' := fun ⟨K₁, h₁, ha⟩ ⟨K₂, h₂, hb⟩ ↦ (hch.total h₁ h₂).elim
        (fun h ↦ ⟨K₂, h₂, mul_mem (h ha) hb⟩) (fun h ↦ ⟨K₁, h₁, mul_mem ha (h hb)⟩)
      inv_mem' := fun ⟨K, hK, ha⟩ ↦ ⟨K, hK, inv_mem ha⟩ }
  SetLike.ext_iff.mp (le_antisymm (sSup_le fun K hK _ hx ↦ ⟨K, hK, hx⟩)
    (fun _ ⟨_, hK, hx⟩ ↦ le_sSup hK hx) : sSup 𝒮 = U) a

private lemma mem_iSup_limit_subbrace {B : Type*} [SkewLeftBrace B] {f : Ordinal.{u} → Subbrace B}
    (hmono : Monotone f) {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) {a : B} :
    a ∈ (⨆ α < o, f α) ↔ ∃ α < o, a ∈ f α := by
  let 𝒮 : Set (Subbrace B) := {K | ∃ α < o, K = f α}
  have heq : (⨆ α < o, f α) = sSup 𝒮 := le_antisymm (iSup₂_le fun α hα ↦ le_sSup ⟨α, hα, rfl⟩)
    (sSup_le fun _ ⟨α, hα, e⟩ ↦ e ▸ le_iSup₂ (f := fun α (_ : α < o) ↦ f α) α hα)
  rw [heq, mem_sSup_chain_subbrace (𝒮 := 𝒮) (fun _ ⟨_, _, e₁⟩ _ ⟨_, _, e₂⟩ _ ↦
    e₁ ▸ e₂ ▸ (le_total _ _).imp (hmono ·) (hmono ·)) ⟨f 0, 0, ho.bot_lt, rfl⟩]
  exact ⟨fun ⟨_, ⟨α, hα, e⟩, ha⟩ ↦ ⟨α, hα, e ▸ ha⟩, fun ⟨α, hα, ha⟩ ↦ ⟨f α, ⟨α, hα, rfl⟩, ha⟩⟩

private lemma exists_nat_eq_of_lt_natCast {n : ℕ} {α : Ordinal.{u}} (h : α < (n : Ordinal.{u})) :
    ∃ k : ℕ, k < n ∧ α = (k : Ordinal.{u}) := by
  induction n generalizing α with
  | zero => exact (not_lt_bot h).elim
  | succ m ih =>
    rw [Nat.cast_succ, Order.lt_add_one_iff] at h
    exact (eq_or_lt_of_le h).elim (fun e ↦ ⟨m, Nat.lt_succ_self m, e⟩) fun hlt ↦
      let ⟨k, hk, e⟩ := ih hlt; ⟨k, Nat.lt_succ_of_lt hk, e⟩

private lemma not_isSuccLimit_of_le_natCast {n : ℕ} {o : Ordinal.{u}}
    (h : o ≤ (n : Ordinal.{u})) (ho : Order.IsSuccLimit o) : False := by
  obtain ⟨_ | m, _, rfl⟩ := exists_nat_eq_of_lt_natCast
    (lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
  · exact ho.ne_bot rfl
  · rw [Nat.cast_succ, ← Order.succ_eq_add_one] at ho; exact Order.not_isSuccLimit_succ _ ho

private lemma isSerial_of_ordinal_chain {α : Type*} [CompleteLattice α] {μ : Ordinal.{u}}
    {f : Ordinal.{u} → α} (hmono : Monotone f)
    (hlim : ∀ o ≤ μ, Order.IsSuccLimit o → f o = ⨆ β < o, f β) :
    let 𝒞 : Set α := {K | ∃ β ≤ μ, K = f β}
    IsChain (· ≤ ·) 𝒞 ∧ (∀ T ⊆ 𝒞, T.Nonempty → sSup T ∈ 𝒞 ∧ sInf T ∈ 𝒞) ∧
      ∀ D E, IsConsecutive 𝒞 D E → ∃ δ < μ, D = f δ ∧ E = f (δ + 1) := by
  intro 𝒞
  refine ⟨fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ _ ↦ ha ▸ hb ▸ (le_total _ _).imp (hmono ·) (hmono ·),
    fun T hT hne ↦ ⟨?_, ?_⟩, fun D E hDE ↦ ?_⟩
  · let S : Set Ordinal.{u} := {a | a ≤ μ ∧ ∀ K ∈ T, K ≤ f a}
    have hγ : sInf S ∈ S := csInf_mem ⟨μ, le_rfl, fun _ hK ↦ let ⟨_, ha, e⟩ := hT hK; e ▸ hmono ha⟩
    have hgt : ∀ δ < sInf S, ∃ a, f a ∈ T ∧ δ < a := fun δ hδ ↦ by
      have hnu : ¬ ∀ K ∈ T, K ≤ f δ := fun hub ↦
        (not_le_of_gt hδ) (csInf_le' (s := S) ⟨hδ.le.trans hγ.1, hub⟩)
      push Not at hnu; obtain ⟨K, hKT, hnl⟩ := hnu; obtain ⟨a, _, rfl⟩ := hT hKT
      exact ⟨a, hKT, lt_of_not_ge fun h ↦ hnl (hmono h)⟩
    refine ⟨sInf S, hγ.1, le_antisymm (sSup_le hγ.2) ?_⟩
    rcases ordinal_zero_or_succ_or_limit (sInf S) with h0γ | ⟨⟨δ, hδ⟩ | hlimγ⟩
    · obtain ⟨_, hK₀⟩ := hne; obtain ⟨_, _, rfl⟩ := hT hK₀
      exact h0γ ▸ (hmono bot_le).trans (le_sSup hK₀)
    · obtain ⟨_, hKT, hδa⟩ := hgt δ (hδ ▸ Order.succ_eq_add_one δ ▸ Order.lt_succ δ)
      exact (hmono (hδ ▸ Order.add_one_le_of_lt hδa)).trans (le_sSup hKT)
    · rw [hlim (sInf S) hγ.1 hlimγ]
      exact iSup₂_le fun δ hδ ↦ let ⟨_, hKT, hδa⟩ := hgt δ hδ; (hmono hδa.le).trans (le_sSup hKT)
  · let S : Set Ordinal.{u} := {a | a ≤ μ ∧ f a ∈ T}
    have hγ : sInf S ∈ S := csInf_mem (hne.elim fun _ hK ↦ let ⟨a, ha, e⟩ := hT hK; ⟨a, ha, e ▸ hK⟩)
    exact ⟨sInf S, hγ.1, le_antisymm (sInf_le hγ.2) (le_sInf fun _ hK ↦
      let ⟨_, ha, e⟩ := hT hK; e ▸ hmono (csInf_le' (s := S) ⟨ha, e ▸ hK⟩))⟩
  · obtain ⟨⟨a, _, rfl⟩, ⟨b, hb, rfl⟩, hlt, hno⟩ := isConsecutive_iff.mp hDE
    let S : Set Ordinal.{u} := {γ | γ ≤ μ ∧ f a < f γ}
    have hγ₀ : sInf S ∈ S := csInf_mem ⟨b, hb, hlt⟩
    have hfγ₀ : f (sInf S) = f b := (eq_or_lt_of_le (hmono (csInf_le' (s := S)
      ⟨hb, hlt⟩))).resolve_right fun hlt' ↦ hno (f (sInf S)) ⟨sInf S, hγ₀.1, rfl⟩ ⟨hγ₀.2, hlt'⟩
    have hle_a : ∀ δ < sInf S, f δ ≤ f a := fun δ hδ ↦ by
      by_contra hnot; exact (not_le_of_gt hδ) (csInf_le' (s := S) ⟨hδ.le.trans hγ₀.1,
        (le_total a δ).elim (fun ha ↦ lt_of_le_of_ne (hmono ha) fun e ↦ hnot e.symm.le)
          fun hx ↦ (hnot (hmono hx)).elim⟩)
    rcases ordinal_zero_or_succ_or_limit (sInf S) with h0' | ⟨⟨δ, hδ⟩ | hlimγ⟩
    · exact ((h0' ▸ hγ₀.2).not_ge (hmono bot_le)).elim
    · have hs : δ < δ + 1 := Order.succ_eq_add_one δ ▸ Order.lt_succ δ
      exact ⟨δ, lt_of_lt_of_le hs (hδ ▸ hγ₀.1), le_antisymm (hmono (Order.lt_add_one_iff.mp
        (lt_of_not_ge <| ((hδ ▸ hγ₀.2).not_ge <| hmono ·)))) (hle_a δ (hδ ▸ hs)), (hδ ▸ hfγ₀).symm⟩
    · exact (hγ₀.2.not_ge (hlim (sInf S) hγ₀.1 hlimγ ▸ iSup₂_le hle_a)).elim

/-- **Lemma (line 700, ascendant)**: every ascendant subbrace is serial. -/
theorem IsAscendant.isSerial {C : Subbrace A} (hC : IsAscendant C) : IsSerial C :=
  let ⟨μ, _, hmono, h0, hμ, hid, hlim⟩ := hC
  let ⟨hchain, hcomp, hconsec⟩ := isSerial_of_ordinal_chain hmono hlim
  ⟨_, hchain, hcomp, ⟨0, bot_le, h0.symm⟩, ⟨μ, le_rfl, hμ.symm⟩,
    fun _ ⟨_, _, e⟩ ↦ e ▸ h0 ▸ hmono bot_le, fun D E hDE ↦
      let ⟨δ, hδ, hD, hE⟩ := hconsec D E hDE; hD ▸ hE ▸ hid δ hδ⟩
/-- **Lemma (line 700, descendant)**: every descendant subbrace is serial. -/
theorem IsDescendant.isSerial {C : Subbrace A} (hC : IsDescendant C) : IsSerial C := by
  obtain ⟨μ, f, hanti, h0, hμ, hid, hlim⟩ := hC; let td := @OrderDual.toDual (Subbrace A)
  obtain ⟨_, hcomp, hconsec⟩ := isSerial_of_ordinal_chain (f := fun α ↦ td (f α))
    (fun _ _ h ↦ hanti h) hlim
  refine ⟨{K | ∃ α ≤ μ, K = f α}, fun _ ⟨_, _, hα⟩ _ ⟨_, _, hβ⟩ _ ↦
      hα ▸ hβ ▸ (le_total _ _).elim (fun h ↦ Or.inr (hanti h)) (fun h ↦ Or.inl (hanti h)),
    fun T hT hne ↦ ?_, ⟨μ, le_rfl, hμ.symm⟩, ⟨0, bot_le, h0.symm⟩,
    fun _ ⟨_, hα, e⟩ ↦ e ▸ hμ ▸ hanti hα, fun D E hDE ↦ ?_⟩
  · have hT' : td '' T ⊆ {K | ∃ α ≤ μ, K = td (f α)} := fun _ ⟨_, hK, e⟩ ↦
      let ⟨α, hα, eK⟩ := hT hK; ⟨α, hα, e ▸ congrArg td eK⟩
    obtain ⟨⟨α₁, hα₁, hEq₁⟩, ⟨α₂, hα₂, hEq₂⟩⟩ := hcomp _ hT' (hne.image td)
    have hsup : td (sSup T) = sInf (td '' T) := le_antisymm
      (le_sInf fun _ ⟨K, hK, e⟩ ↦ e ▸ OrderDual.toDual_le_toDual.mpr (le_sSup hK))
      (OrderDual.toDual_le_toDual.mpr <| sSup_le fun K hK ↦ sInf_le (s := td '' T) ⟨K, hK, rfl⟩)
    have hinf : td (sInf T) = sSup (td '' T) := le_antisymm
      (OrderDual.toDual_le_toDual.mpr <| le_sInf fun K hK ↦ le_sSup (s := td '' T) ⟨K, hK, rfl⟩)
      (sSup_le fun _ ⟨K, hK, e⟩ ↦ e ▸ OrderDual.toDual_le_toDual.mpr (sInf_le hK))
    exact ⟨⟨α₂, hα₂, OrderDual.toDual.injective (hsup.trans hEq₂)⟩,
      ⟨α₁, hα₁, OrderDual.toDual.injective (hinf.trans hEq₁)⟩⟩
  · obtain ⟨⟨α, hα, hD⟩, ⟨β, hβ, hE⟩, hlt, hno⟩ := isConsecutive_iff.mp hDE
    obtain ⟨δ, hδ, hE_eq, hD_eq⟩ := hconsec (td E) (td D) <| isConsecutive_iff.mpr
      ⟨⟨β, hβ, congrArg td hE⟩, ⟨α, hα, congrArg td hD⟩, hlt, fun K ⟨γ, hγ, e⟩ ⟨h1, h2⟩ ↦
        hno (OrderDual.ofDual K) ⟨γ, hγ, by rw [e]; rfl⟩ ⟨h2, h1⟩⟩
    rw [OrderDual.toDual.injective hD_eq, OrderDual.toDual.injective hE_eq]; exact hid δ hδ

private lemma ascendingChain_of_fin_subideal {C : Subbrace A} {n : ℕ}
    {f : Fin (n + 1) → Subbrace A} (h0 : f 0 = C) (hlast : f (Fin.last n) = ⊤)
    (hstep : ∀ i : Fin n, IsIdealIn (f i.castSucc) (f i.succ)) :
    ∃ g : Ordinal.{u} → Subbrace A, IsAscendingSubbraceChain C (n : Ordinal.{u}) g := by
  classical
  have hfm : Monotone f := fun ⟨a, _⟩ ⟨b, _⟩ hij ↦ by
    simp only [Fin.mk_le_mk] at hij
    induction b with
    | zero => exact (Nat.eq_zero_of_le_zero hij) ▸ le_rfl
    | succ b ih => exact (eq_or_lt_of_le hij).elim (· ▸ le_rfl) fun _ ↦
        (ih (by omega) (by omega)).trans (hstep ⟨b, by omega⟩).1
  let g : Ordinal.{u} → Subbrace A := fun α ↦
    if h : ∃ k : Fin (n + 1), α = (k.1 : Ordinal.{u}) then f h.choose else ⊤
  have hg : ∀ j : Fin (n + 1), g (j.1 : Ordinal.{u}) = f j := fun j ↦ by
    dsimp only [g]; split_ifs with h
    · exact congrArg f (Fin.ext (Nat.cast_inj.mp h.choose_spec.symm))
    · exact (h ⟨j, rfl⟩).elim
  refine ⟨g, fun α β hαβ ↦ by
      dsimp only [g]; split_ifs with h₁ h₂ h₂
      · exact hfm (Fin.mk_le_mk.mpr (Nat.cast_le.mp (h₁.choose_spec ▸ h₂.choose_spec ▸ hαβ)))
      · exact le_top
      · obtain ⟨j, hj, rfl⟩ := exists_nat_eq_of_lt_natCast
          (lt_of_le_of_lt (h₂.choose_spec ▸ hαβ) (Nat.cast_lt.mpr h₂.choose.2))
        exact (h₁ ⟨⟨j, hj⟩, rfl⟩).elim
      · exact le_top,
    by rw [show (0 : Ordinal.{u}) = ((0 : Fin (n + 1)).1 : Ordinal.{u}) by simp, hg, h0],
    by rw [show (n : Ordinal.{u}) = ((Fin.last n).1 : Ordinal.{u}) by simp, hg, hlast],
    fun α hα ↦ by
      obtain ⟨k, hk, rfl⟩ := exists_nat_eq_of_lt_natCast hα
      have h1 := hg (⟨k, hk⟩ : Fin n).castSucc; have h2 := hg (⟨k, hk⟩ : Fin n).succ
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ] at h1 h2
      rw [h1, h2]; exact hstep ⟨k, hk⟩,
    fun _ ho hlim ↦ (not_isSuccLimit_of_le_natCast ho hlim).elim⟩

/-- **Lemma (line 699, ascendant)**: every subideal is ascendant. -/
theorem IsSubideal.isAscendant {C : Subbrace A} (hC : IsSubideal C) : IsAscendant C :=
  let ⟨n, _, h0, hlast, hstep⟩ := isSubideal_iff.mp hC
  let ⟨g, hg⟩ := ascendingChain_of_fin_subideal h0 hlast hstep; ⟨(n : Ordinal.{u}), g, hg⟩
/-- For a subideal $C$, its ascendant length equals its subideal defect (line 685). -/
theorem IsSubideal.ascendantLength_eq_subidealDefect {C : Subbrace A} (hC : IsSubideal C) :
    ascendantLength C = (subidealDefect C : Ordinal.{u}) := by
  let P : Set ℕ := {n | ∃ f : Fin (n + 1) → Subbrace A,
    f 0 = C ∧ f (Fin.last n) = ⊤ ∧ ∀ i : Fin n, IsIdealIn (f i.castSucc) (f i.succ)}
  obtain ⟨_, h0, hlast, hstep⟩ := Nat.sInf_mem (s := P) (isSubideal_iff.mp hC)
  refine le_antisymm (csInf_le' (ascendingChain_of_fin_subideal h0 hlast hstep))
    (le_csInf hC.isAscendant fun μ ⟨g, hg⟩ ↦ le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨k, _, rfl⟩ := exists_nat_eq_of_lt_natCast hlt
  exact (not_le_of_gt (Nat.cast_lt.mp hlt)) (Nat.sInf_le (s := P) ⟨fun i ↦ g (i.1 : Ordinal.{u}),
    by simpa using hg.2.1, by simpa using hg.2.2.1, fun i ↦ by
      simpa [Nat.cast_succ] using hg.2.2.2.1 (i.1 : Ordinal.{u}) (Nat.cast_lt.mpr i.2)⟩)
/-- **Lemma (line 699, descendant)**: every subideal is descendant. -/
theorem IsSubideal.isDescendant {C : Subbrace A} (hC : IsSubideal C) : IsDescendant C :=
  let ⟨n, hn⟩ := (isSubideal_iff_exists_idealClosureSeries_nat C).mp hC
  (isDescendant_iff_exists_idealClosureSeries C).mpr ⟨(n : Ordinal.{u}), hn⟩
/-- **Lemma (line 699, serial)**: every subideal is serial. -/
theorem IsSubideal.isSerial {C : Subbrace A} (hC : IsSubideal C) : IsSerial C :=
  hC.isAscendant.isSerial
/-- **Lemma (line 701, subideal)**: $C \cap D$ is subideal in $D$ when $C$ is subideal in $A$. -/
theorem IsSubideal.comap_subtype {C : Subbrace A} (hC : IsSubideal C) (D : Subbrace A) :
    IsSubideal (C.comap D.subtype) :=
  let ⟨n, f, h0, hlast, hstep⟩ := isSubideal_iff.mp hC
  ⟨n, fun i ↦ (f i).comap D.subtype, h0 ▸ rfl, by ext x; simp [hlast],
    fun i ↦ (hstep i).comap D.subtype⟩
/-- **Lemma (line 701, ascendant)**: $C \cap D$ is ascendant in $D$ when $C$ is ascendant. -/
theorem IsAscendant.comap_subtype {C : Subbrace A} (hC : IsAscendant C) (D : Subbrace A) :
    IsAscendant (C.comap D.subtype) := by
  obtain ⟨μ, f, hmono, h0, hμ, hid, hlim⟩ := hC
  have hg : Monotone (fun α ↦ (f α).comap D.subtype) := fun _ _ h _ hx ↦ hmono h hx
  refine ⟨μ, fun α ↦ (f α).comap D.subtype, hg, h0 ▸ rfl, by ext x; simp [hμ],
    fun α hα ↦ (hid α hα).comap D.subtype, fun o hoμ ho ↦ Subbrace.ext fun x ↦ ?_⟩
  rw [mem_iSup_limit_subbrace hg ho]
  change x.1 ∈ f o ↔ ∃ α < o, x.1 ∈ f α; rw [hlim o hoμ ho, mem_iSup_limit_subbrace hmono ho]
/-- **Lemma (line 701, descendant)**: $C \cap D$ is descendant in $D$ when $C$ is descendant. -/
theorem IsDescendant.comap_subtype {C : Subbrace A} (hC : IsDescendant C) (D : Subbrace A) :
    IsDescendant (C.comap D.subtype) := by
  obtain ⟨μ, f, hanti, h0, hμ, hid, hlim⟩ := hC
  refine ⟨μ, fun α ↦ (f α).comap D.subtype, fun _ _ h _ hx ↦ hanti h hx, by ext x; simp [h0],
    hμ ▸ rfl, fun α hα ↦ (hid α hα).comap D.subtype, fun o hoμ ho ↦ le_antisymm
      (le_iInf₂ fun α hα _ hx ↦ (iInf₂_le (f := fun β (_ : β < o) ↦ f β) α hα) (hlim o hoμ ho ▸ hx))
      fun x hx ↦ ?_⟩
  change x.1 ∈ f o; rw [hlim o hoμ ho]
  exact Subbrace.mem_sInf.mpr fun _ ⟨α, hαEq⟩ ↦ hαEq ▸ Subbrace.mem_sInf.mpr fun _ ⟨hα, e⟩ ↦
    e ▸ (iInf₂_le (f := fun α (_ : α < o) ↦ (f α).comap D.subtype) α hα hx : x ∈ (f α).comap _)
/-- **Lemma (line 701, serial)**: $C \cap D$ is serial in $D$ when $C$ is serial in $A$. -/
theorem IsSerial.comap_subtype {C : Subbrace A} (hC : IsSerial C) (D : Subbrace A) :
    IsSerial (C.comap D.subtype) := by
  obtain ⟨𝒞, hchain, hcomp, hC_mem, htop_mem, hC_le, hconsec⟩ := hC
  let g : Subbrace A → Subbrace D := fun K ↦ K.comap D.subtype
  have hgm : Monotone g := fun _ _ h _ hx ↦ h hx
  have hg_sSup : ∀ T ⊆ 𝒞, T.Nonempty → g (sSup T) = sSup (g '' T) := fun T hT hne ↦ by
    ext x; change x.1 ∈ sSup T ↔ x ∈ sSup (g '' T)
    rw [mem_sSup_chain_subbrace (hchain.mono hT) hne, mem_sSup_chain_subbrace (𝒮 := g '' T)
      (fun _ ⟨_, h₁, e₁⟩ _ ⟨_, h₂, e₂⟩ _ ↦ e₁ ▸ e₂ ▸ ((hchain.mono hT).total h₁ h₂).imp
        (hgm ·) (hgm ·)) (hne.image g)]
    exact ⟨fun ⟨K, hK, hx⟩ ↦ ⟨g K, ⟨K, hK, rfl⟩, hx⟩, fun ⟨_, ⟨K, hK, rfl⟩, hx⟩ ↦ ⟨K, hK, hx⟩⟩
  have hg_sInf : ∀ T ⊆ 𝒞, g (sInf T) = sInf (g '' T) := fun T _ ↦ Subbrace.ext fun x ↦ by
    simp only [g, Subbrace.mem_comap, Subbrace.subtype_apply, Subbrace.mem_sInf, Set.mem_image]
    exact ⟨fun h _ ⟨K, hK, e⟩ ↦ e ▸ h K hK, fun h K hK ↦ h (g K) ⟨K, hK, rfl⟩⟩
  refine ⟨g '' 𝒞, fun _ ⟨_, h₁, e₁⟩ _ ⟨_, h₂, e₂⟩ _ ↦
      e₁ ▸ e₂ ▸ (hchain.total h₁ h₂).imp (hgm ·) (hgm ·),
    fun U hU hne ↦ ?_, ⟨C, hC_mem, rfl⟩, ⟨⊤, htop_mem, by ext x; simp [g]⟩,
    fun _ ⟨K, hK, e⟩ ↦ e ▸ hgm (hC_le K hK), fun _ _ hJI' ↦ ?_⟩
  · let T := {K ∈ 𝒞 | g K ∈ U}
    have hgT : g '' T = U := Set.ext fun _ ↦
      ⟨fun ⟨_, hK, e⟩ ↦ e ▸ hK.2, fun hM ↦ let ⟨K, hK, e⟩ := hU hM; ⟨K, ⟨hK, e ▸ hM⟩, e⟩⟩
    have hTne : T.Nonempty := hne.elim fun _ hM ↦ let ⟨K, hK, e⟩ := hU hM; ⟨K, hK, e ▸ hM⟩
    exact ⟨hgT ▸ hg_sSup T (fun _ h ↦ h.1) hTne ▸ ⟨sSup T, (hcomp T (fun _ h ↦ h.1) hTne).1, rfl⟩,
      hgT ▸ hg_sInf T (fun _ h ↦ h.1) ▸ ⟨sInf T, (hcomp T (fun _ h ↦ h.1) hTne).2, rfl⟩⟩
  · obtain ⟨⟨J₀, hJ₀, rfl⟩, ⟨I₀, hI₀, rfl⟩, hlt, hno⟩ := isConsecutive_iff.mp hJI'
    let 𝒞_lo := {K ∈ 𝒞 | g K ≤ g J₀}; let 𝒞_hi := {K ∈ 𝒞 | g I₀ ≤ g K}
    have hgJ : g (sSup 𝒞_lo) = g J₀ := (hg_sSup 𝒞_lo (fun _ h ↦ h.1) ⟨J₀, hJ₀, le_rfl⟩).trans <|
      le_antisymm (sSup_le fun _ ⟨_, hK, e⟩ ↦ e ▸ hK.2) (le_sSup ⟨J₀, ⟨hJ₀, le_rfl⟩, rfl⟩)
    have hgI : g (sInf 𝒞_hi) = g I₀ := (hg_sInf 𝒞_hi (fun _ h ↦ h.1)).trans <|
      le_antisymm (sInf_le ⟨I₀, ⟨hI₀, le_rfl⟩, rfl⟩) (le_sInf fun _ ⟨_, hK, e⟩ ↦ e ▸ hK.2)
    rw [← hgJ, ← hgI]
    exact (hconsec _ _ <| isConsecutive_iff.mpr
      ⟨(hcomp 𝒞_lo (fun _ h ↦ h.1) ⟨J₀, hJ₀, le_rfl⟩).1,
        (hcomp 𝒞_hi (fun _ h ↦ h.1) ⟨I₀, hI₀, le_rfl⟩).2,
        lt_of_le_of_ne (sSup_le fun _ h₁ ↦ le_sInf fun _ h₂ ↦ (hchain.total h₁.1 h₂.1).resolve_right
          fun h ↦ not_le_of_gt hlt (h₂.2.trans ((hgm h).trans h₁.2)))
          fun e ↦ hlt.ne (hgJ.symm.trans (e ▸ hgI)),
        fun K hK ⟨hJK, hKI⟩ ↦ (eq_or_lt_of_le (hgJ ▸ hgm hJK.le)).elim
          (fun h1 ↦ hJK.not_ge (le_sSup ⟨hK, h1.symm.le⟩)) fun h1 ↦
            (eq_or_lt_of_le (hgI ▸ hgm hKI.le)).elim (hKI.not_ge <| sInf_le ⟨hK, ·.symm.le⟩)
              fun h2 ↦ hno (g K) ⟨K, hK, rfl⟩ ⟨h1, h2⟩⟩).comap D.subtype

/-- **Lemma (line 702, subideal)**: $CI/I$ is subideal in $A/I$ when $C$ is subideal in $A$. -/
theorem IsSubideal.map_quotient {C : Subbrace A} (hC : IsSubideal C) (I : Ideal A) :
    IsSubideal (C.map (Ideal.Quotient.mk I)) :=
  let ⟨n, f, h0, hlast, hstep⟩ := isSubideal_iff.mp hC
  ⟨n, fun i ↦ (f i).map (Ideal.Quotient.mk I), h0 ▸ rfl, by
    ext q; exact ⟨fun _ ↦ trivial, fun _ ↦
      let ⟨a, e⟩ := Ideal.Quotient.mk_surjective I q; ⟨a, hlast ▸ Subbrace.mem_top a, e⟩⟩,
    fun i ↦ (hstep i).map (Ideal.Quotient.mk I)⟩
/-- **Lemma (line 702, ascendant)**: $CI/I$ is ascendant in $A/I$ when $C$ is ascendant in $A$. -/
theorem IsAscendant.map_quotient {C : Subbrace A} (hC : IsAscendant C) (I : Ideal A) :
    IsAscendant (C.map (Ideal.Quotient.mk I)) := by
  obtain ⟨μ, f, hmono, h0, hμ, hid, hlim⟩ := hC; let q := Ideal.Quotient.mk I
  have hg : Monotone (fun α ↦ (f α).map q) := fun _ _ h _ ⟨a, ha, e⟩ ↦ ⟨a, hmono h ha, e⟩
  refine ⟨μ, fun α ↦ (f α).map q, hg, h0 ▸ rfl, by
    ext y; exact ⟨fun _ ↦ trivial, fun _ ↦
      let ⟨a, e⟩ := Ideal.Quotient.mk_surjective I y; ⟨a, hμ ▸ Subbrace.mem_top a, e⟩⟩,
    fun α hα ↦ (hid α hα).map q, fun o hoμ ho ↦ Subbrace.ext fun y ↦ ?_⟩
  rw [mem_iSup_limit_subbrace hg ho]
  simp only [Subbrace.mem_map, hlim o hoμ ho, mem_iSup_limit_subbrace hmono ho]
  exact ⟨fun ⟨a, ⟨α, hα, ha⟩, e⟩ ↦ ⟨α, hα, a, ha, e⟩, fun ⟨α, hα, a, ha, e⟩ ↦ ⟨a, ⟨α, hα, ha⟩, e⟩⟩

private lemma map_idealClosureIn_ideal {C : Subbrace A} {I : Ideal A} (hCI : C ≤ I.toSubbrace)
    {D : Subbrace I} (hCD : C.comap I.subtype ≤ D) :
    (idealClosureIn (C.comap I.subtype) D).map I.subtype = idealClosureIn C (D.map I.subtype) := by
  refine le_antisymm ?_ (idealClosureIn_le
    (fun x hx ↦ Subbrace.mem_map.mpr ⟨⟨x, hCI hx⟩, le_idealClosureIn hCD hx, rfl⟩)
    ((isIdealIn_idealClosureIn _ D).map I.subtype))
  have hcom : (D.map I.subtype).comap I.subtype = D := Subbrace.ext fun x ↦
    ⟨fun ⟨_, hy, e⟩ ↦ Subtype.ext e ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact idealClosureIn_le (D := D) (fun _ hy ↦ le_idealClosureIn (C := C) (D := D.map I.subtype)
    (fun _ hz ↦ Subbrace.mem_map.mpr ⟨⟨_, hCI hz⟩, hCD hz, rfl⟩) hy)
    (hcom ▸ (isIdealIn_idealClosureIn C (D.map I.subtype)).comap I.subtype) hx
private lemma map_idealClosureSeries_idealClosure (C : Subbrace A) (k : ℕ) :
    (idealClosureSeries (C.comap (Ideal.closure (C : Set A)).subtype) (k : Ordinal.{u})).map
        (Ideal.closure (C : Set A)).subtype = idealClosureSeries C ((k + 1 : ℕ) : Ordinal.{u}) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, idealClosureSeries_zero, Nat.zero_add, Nat.cast_one, idealClosureSeries_one]
    exact Subbrace.ext fun a ↦ ⟨fun ⟨x, _, e⟩ ↦ e ▸ x.2, fun ha ↦ ⟨⟨a, ha⟩, trivial, rfl⟩⟩
  | succ k ih =>
    rw [Nat.cast_succ, idealClosureSeries_add_one, map_idealClosureIn_ideal
        (fun _ hx ↦ Ideal.subset_closure hx) (le_idealClosureSeries _ _), ih,
      Nat.cast_succ (k + 1), idealClosureSeries_add_one]

/-- **Lemma (line 703)**: if $C$ is subideal in $A$ of defect $n$, then $C$ is subideal in its
ideal closure $C^A$ of defect $n - 1$. -/
theorem IsSubideal.subidealDefect_comap_idealClosure {C : Subbrace A} (hC : IsSubideal C) :
    IsSubideal (C.comap (Ideal.closure (C : Set A)).subtype) ∧
      subidealDefect (C.comap (Ideal.closure (C : Set A)).subtype) = subidealDefect C - 1 := by
  let I : Ideal A := Ideal.closure (C : Set A); let C' : Subbrace I := C.comap I.subtype
  have hC'_map : C'.map I.subtype = C := Subbrace.ext fun a ↦
    ⟨fun ⟨_, hx, e⟩ ↦ e ▸ hx, fun ha ↦ ⟨⟨a, Ideal.subset_closure ha⟩, ha, rfl⟩⟩
  have hmap_inj : Function.Injective (Subbrace.map I.subtype) := fun S₁ S₂ h ↦ Subbrace.ext fun x ↦
    ⟨fun h₁ ↦ let ⟨_, hy, e⟩ := Subbrace.mem_map.mp (h ▸ Subbrace.mem_map.mpr ⟨x, h₁, rfl⟩)
       Subtype.ext e ▸ hy,
     fun h₂ ↦ let ⟨_, hy, e⟩ := Subbrace.mem_map.mp (h.symm ▸ Subbrace.mem_map.mpr ⟨x, h₂, rfl⟩)
       Subtype.ext e ▸ hy⟩
  have hiff : ∀ k : ℕ, idealClosureSeries C' (k : Ordinal.{u}) = C' ↔
      idealClosureSeries C ((k + 1 : ℕ) : Ordinal.{u}) = C := fun k ↦ by
    rw [← hmap_inj.eq_iff, map_idealClosureSeries_idealClosure C k, hC'_map]
  cases hn : subidealDefect C with
  | zero =>
    have h0 : idealClosureSeries C' (0 : Ordinal.{u}) = C' := by
      have h := idealClosureSeries_subidealDefect C hC
      rw [hn, Nat.cast_zero, idealClosureSeries_zero] at h
      rw [idealClosureSeries_zero]; ext x; simp [C', h.symm]
    exact ⟨(isSubideal_iff_exists_idealClosureSeries_nat C').mpr ⟨0, h0⟩,
      Nat.eq_zero_of_le_zero (subidealDefect_le_of_idealClosureSeries_eq h0)⟩
  | succ m =>
    have hm : idealClosureSeries C' (m : Ordinal.{u}) = C' :=
      (hiff m).mpr (hn ▸ idealClosureSeries_subidealDefect C hC)
    have hsub : IsSubideal C' := (isSubideal_iff_exists_idealClosureSeries_nat C').mpr ⟨m, hm⟩
    have hle : m + 1 ≤ subidealDefect C' + 1 := hn ▸ subidealDefect_le_of_idealClosureSeries_eq
      ((hiff _).mp (idealClosureSeries_subidealDefect C' hsub))
    exact ⟨hsub, Nat.le_antisymm (subidealDefect_le_of_idealClosureSeries_eq hm)
      (Nat.le_of_succ_le_succ hle)⟩

/-! ### 5. Lemma `\label{annihilatorascendant}` and Remark `\label{potenziare}` (L713–737) -/

/-- Along any ascending $c$-series $I$ of length $\mu$, $f(\alpha) := C + I_\alpha$ is an
ascending subbrace chain of length $\mu$ connecting $C$ to $A$. -/
theorem IsAscendingCSeries.isAscendingSubbraceChain_supIdeal {μ : Ordinal.{u}}
    {I : Ordinal.{u} → Ideal A} (hI : IsAscendingCSeries A μ I) (C : Subbrace A) :
    IsAscendingSubbraceChain C μ (fun α ↦ C.supIdeal (I α)) := by
  obtain ⟨hmono, h0, hμ, hcf, hlim⟩ := (isAscendingCSeries_iff (A := A)).mp hI
  have hf : Monotone (fun α ↦ C.supIdeal (I α)) := fun _ _ h _ hx ↦
    (sup_le_sup_left (show (I _).toAddSubgroup ≤ (I _).toAddSubgroup from hmono h)
      C.toAddSubgroup) hx
  refine ⟨hf, by ext; simp [Subbrace.mem_supIdeal, h0], by ext; simp [Subbrace.mem_supIdeal, hμ],
    fun α hα ↦ isIdealIn_supIdeal_of_isCFactor C (hcf α hα), fun o hoμ ho ↦ Subbrace.ext fun a ↦ ?_⟩
  rw [mem_iSup_limit_subbrace hf ho, Subbrace.mem_supIdeal, AddSubgroup.mem_sup_of_normal_right]
  refine ⟨fun ⟨c, hc, u, hu, e⟩ ↦ ?_, fun ⟨β, hβ, ha⟩ ↦ ?_⟩
  · obtain ⟨β, hβ, huβ⟩ := (mem_sSup_limit_ideal_iff hmono ho).mp (hlim o hoμ ho ▸ hu)
    exact ⟨β, hβ, AddSubgroup.mem_sup_of_normal_right.mpr ⟨c, hc, u, huβ, e⟩⟩
  · obtain ⟨c, hc, u, hu, e⟩ := (AddSubgroup.mem_sup_of_normal_right (s := C.toAddSubgroup)).mp ha
    exact ⟨c, hc, u, hmono hβ.le hu, e⟩
/-- **Lemma `\label{annihilatorascendant}` (1)**: in a hypercentral skew left brace $A$, every
subbrace $C$ is ascendant with ascendant length at most the hypercentral length of $A$. -/
theorem IsHypercentral.subbrace_isAscendant (hA : IsHypercentral A) (C : Subbrace A) :
    IsAscendant C ∧ ascendantLength C ≤ hypercentralLength A :=
  have hch := ((isAscendingCSeries_iff (A := A)).mpr ⟨transfiniteUpperCentral_mono,
    transfiniteUpperCentral_zero A, transfiniteUpperCentral_hypercentralLength_eq_top hA,
    fun α _ ↦ ⟨le_transfiniteUpperCentral_add_one α, by
      rintro _ ⟨a, ha, rfl⟩; rw [transfiniteUpperCentral_add_one] at ha; exact ha⟩,
    fun _ _ ho ↦ transfiniteUpperCentral_limit A ho⟩).isAscendingSubbraceChain_supIdeal C
  ⟨⟨_, _, hch⟩, csInf_le' ⟨_, hch⟩⟩
/-- **Lemma `\label{annihilatorascendant}` (2)**: in a centrally nilpotent skew left brace $A$,
every subbrace $C$ is subideal with subideal defect at most the central nilpotency class of $A$. -/
theorem isCentrallyNilpotent_subbrace_isSubideal [IsCentrallyNilpotent A] (C : Subbrace A) :
    IsSubideal C ∧ subidealDefect C ≤ centralNilpotencyClass A :=
  let c := centralNilpotencyClass A
  let f : Fin (c + 1) → Subbrace A := fun i ↦ C.supIdeal (upperCentralSeries A i.1)
  have hf : f 0 = C ∧ f (Fin.last c) = ⊤ ∧ ∀ i : Fin c, IsIdealIn (f i.castSucc) (f i.succ) :=
    ⟨by ext; simp [f, Subbrace.mem_supIdeal],
      by ext; simp [f, Subbrace.mem_supIdeal, c, upperCentralSeries_centralNilpotencyClass_eq_top],
      fun i ↦ isIdealIn_supIdeal_of_isCFactor C
        ⟨le_upperCentralSeries_succ i.1, (map_upperCentralSeries_succ i.1).le⟩⟩
  ⟨⟨c, f, hf⟩, Nat.sInf_le ⟨f, hf⟩⟩
/-- **Lemma `\label{annihilatorascendant}` (3)**: in a locally centrally nilpotent skew left
brace $A$, every subbrace $C$ is serial. -/
theorem IsLocallyCentrallyNilpotent.subbrace_isSerial (hA : IsLocallyCentrallyNilpotent A)
    (C : Subbrace A) : IsSerial C := by
  obtain ⟨ℳ, hmax, _⟩ := IsChain.exists_maxChain (c := (∅ : Set (Set.Ici C))) (fun _ h ↦ h.elim)
  let 𝒞 : Set (Subbrace A) := Subtype.val '' ℳ
  have hchain : IsChain (· ≤ ·) 𝒞 := fun _ ⟨_, hx, ex⟩ _ ⟨_, hy, ey⟩ hne ↦
    ex ▸ ey ▸ hmax.1 hx hy fun h ↦ hne (ex ▸ ey ▸ congrArg Subtype.val h)
  have hmem : ∀ X : Subbrace A, C ≤ X → (∀ Y ∈ 𝒞, Y ≤ X ∨ X ≤ Y) → X ∈ 𝒞 := fun X hCX hX ↦
    ⟨⟨X, hCX⟩, (hmax.2 (hmax.1.insert (a := (⟨X, hCX⟩ : Set.Ici C)) fun y hy _ ↦
      (hX y.1 ⟨y, hy, rfl⟩).symm) (Set.subset_insert _ ℳ)) ▸ Set.mem_insert _ ℳ, rfl⟩
  refine ⟨𝒞, hchain, fun T hT hne ↦
    ⟨hmem (sSup T) (hne.elim fun _ hK ↦ let ⟨x, _, e⟩ := hT hK; (e ▸ x.2).trans (le_sSup hK))
      fun Y hY ↦ (Classical.em (∀ t ∈ T, t ≤ Y)).elim (Or.inr ∘ sSup_le) fun h ↦ by
        push Not at h; obtain ⟨t, ht, hnt⟩ := h
        exact Or.inl (((hchain.total (hT ht) hY).resolve_left hnt).trans (le_sSup ht)),
     hmem (sInf T) (le_sInf fun _ hK ↦ let ⟨x, _, e⟩ := hT hK; e ▸ x.2) fun Y hY ↦
      (Classical.em (∀ t ∈ T, Y ≤ t)).elim (Or.inl ∘ le_sInf) fun h ↦ by
        push Not at h; obtain ⟨t, ht, hnt⟩ := h
        exact Or.inr ((sInf_le ht).trans ((hchain.total (hT ht) hY).resolve_right hnt))⟩,
    hmem C le_rfl fun _ ⟨x, _, e⟩ ↦ Or.inr (e ▸ x.2), hmem ⊤ le_top fun _ _ ↦ Or.inl le_top,
    fun _ ⟨x, _, e⟩ ↦ e ▸ x.2, fun D E hDE_c ↦ ?_⟩
  obtain ⟨hD, hE, hDE, hno⟩ := isConsecutive_iff.mp hDE_c
  refine ⟨hDE.le, (hA.subbrace E).maximalSubbrace_isIdeal (isMaximalSubbrace_iff.mpr
    ⟨fun htop ↦ hDE.ne (le_antisymm hDE.le fun e he ↦
        (htop ▸ Subbrace.mem_top (⟨e, he⟩ : E) : (⟨e, he⟩ : E) ∈ D.comap E.subtype)),
     fun K hDK ↦ ?_⟩)⟩
  let K' : Subbrace A := K.map E.subtype
  have hDK' : D ≤ K' := fun d hd ↦ Subbrace.mem_map.mpr ⟨⟨d, hDE.le hd⟩, hDK.le hd, rfl⟩
  have hK'E : K' ≤ E := fun _ ⟨x, _, e⟩ ↦ e ▸ x.2
  have hK'_eq : K' = E := (eq_or_lt_of_le hK'E).resolve_right fun hlt ↦ hno K'
    (hmem K' ((let ⟨x, _, e⟩ := hD; e ▸ x.2 : C ≤ D).trans hDK') fun Y hY ↦
      (hchain.total hY hD).elim (fun h ↦ Or.inl (h.trans hDK')) fun hDY ↦
        (hchain.total hE hY).elim (fun h ↦ Or.inr (hK'E.trans h)) fun hYE ↦
          (eq_or_lt_of_le hDY).elim (fun e ↦ Or.inl (e ▸ hDK')) fun h1 ↦
            (eq_or_lt_of_le hYE).elim (fun e ↦ Or.inr (e ▸ hK'E)) fun h2 ↦ (hno Y hY ⟨h1, h2⟩).elim)
    ⟨lt_of_le_of_ne hDK' fun e ↦ hDK.ne <| le_antisymm hDK.le fun x hx ↦
      show x.1 ∈ D from e ▸ Subbrace.mem_map.mpr ⟨x, hx, rfl⟩, hlt⟩
  exact eq_top_iff.mpr fun x _ ↦
    let ⟨_, hy, e⟩ := Subbrace.mem_map.mp (hK'_eq.symm ▸ x.2 : x.1 ∈ K'); Subtype.ext e ▸ hy
/-- **Remark `\label{potenziare}` (left ideals)**: $L + I_\alpha$ is a chain of left ideals. -/
theorem IsAscendingCSeries.exists_ascending_leftIdeal_chain {μ : Ordinal.{u}}
    {I : Ordinal.{u} → Ideal A} (hI : IsAscendingCSeries A μ I) {L : Subbrace A}
    (hL : L.IsLeftIdeal) : ∃ f, IsAscendingSubbraceChain L μ f ∧ ∀ α, (f α).IsLeftIdeal :=
  ⟨fun α ↦ L.supIdeal (I α), hI.isAscendingSubbraceChain_supIdeal L,
    fun α ↦ isLeftIdeal_supIdeal hL (I α)⟩
/-- **Remark `\label{potenziare}` (strong left ideals)**: $L + I_\alpha$ is a chain of strong
left ideals. -/
theorem IsAscendingCSeries.exists_ascending_strongLeftIdeal_chain {μ : Ordinal.{u}}
    {I : Ordinal.{u} → Ideal A} (hI : IsAscendingCSeries A μ I) {L : Subbrace A}
    (hL : L.IsStrongLeftIdeal) :
    ∃ f, IsAscendingSubbraceChain L μ f ∧ ∀ α, (f α).IsStrongLeftIdeal :=
  ⟨fun α ↦ L.supIdeal (I α), hI.isAscendingSubbraceChain_supIdeal L,
    fun α ↦ isStrongLeftIdeal_supIdeal hL (I α)⟩

end OrdinalTheory
end Papers.arxiv_2310_07474
