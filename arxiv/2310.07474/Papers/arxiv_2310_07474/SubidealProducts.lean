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

public import Papers.arxiv_2310_07474.HypercentralIdeals
public import Papers.arxiv_2310_07474.SerialSubbraces
public import Papers.arxiv_2310_07474.ExampleC
public import Papers.arxiv_2310_07474.ExampleD

/-!
# Products of Ascendant/Subideal Subbraces with $B$-Hypercentral Ideals and Subideal Bridges

Formalization of Theorem `\ref{produhypercentral}` parts (2) and (3)
(`main.tex`, L1043–1072) together with direct `IsSubideal` bridge
corollaries for Examples `\ref{ex:triv_nosubnilid}` (Example C, L1352) and `\ref{ex:D}`
(Example D, L1446).

## Main declarations

- **Subbrace–ideal join**: `Papers.arxiv_2310_07474.supIdeal_eq_sup`,
  `Papers.arxiv_2310_07474.mem_sup_ideal_iff_add`,
  `Papers.arxiv_2310_07474.mem_sup_ideal_iff_mul`.
- **Ascendant chain & upper central series transport**:
  `Papers.arxiv_2310_07474.IsAscendingSubbraceChain.comap_subtype`,
  `Papers.arxiv_2310_07474.IsAscendingSubbraceChain.map_surjective`,
  `Papers.arxiv_2310_07474.IsAscendant.exists_chain_ascendantLength`,
  `Papers.arxiv_2310_07474.comap_transfiniteUpperCentral_le`,
  `Papers.arxiv_2310_07474.transfiniteUpperCentral_eq_top_of_surjective`.
- **Theorem `\ref{produhypercentral}` (3)** (L1051–1068):
  `Papers.arxiv_2310_07474.le_transfiniteUpperCentral_of_central_ideal_sup`,
  `Papers.arxiv_2310_07474.isHypercentral_sup_ideal_and_length_le`,
  `Papers.arxiv_2310_07474.isHypercentral_sup_ideal`,
  `Papers.arxiv_2310_07474.hypercentralLength_sup_ideal_le`.
- **Theorem `\ref{produhypercentral}` (2)** (L1047, L1071):
  `Papers.arxiv_2310_07474.isCentrallyNilpotent_sup_ideal_and_class_le`,
  `Papers.arxiv_2310_07474.isCentrallyNilpotent_sup_ideal`,
  `Papers.arxiv_2310_07474.centralNilpotencyClass_sup_ideal_le`.
- **Example C & D `IsSubideal` bridges**:
  `Papers.arxiv_2310_07474.isSubideal_exCSocISubbrace`,
  `Papers.arxiv_2310_07474.subidealDefect_exCSocISubbrace`,
  `Papers.arxiv_2310_07474.all_subbraces_isSubideal_exDBrace`,
  `Papers.arxiv_2310_07474.exists_leftBrace_all_subbraces_isSubideal_not_solvable`.

## Source correspondence

- `main.tex` (arXiv:2310.07474):
  - Theorem `\label{produhypercentral}` (3) (L1051–1068):
    `isHypercentral_sup_ideal_and_length_le`, `isHypercentral_sup_ideal`,
    `hypercentralLength_sup_ideal_le`.
  - Theorem `\label{produhypercentral}` (2) (L1047, L1071):
    `isCentrallyNilpotent_sup_ideal_and_class_le`, `isCentrallyNilpotent_sup_ideal`,
    `centralNilpotencyClass_sup_ideal_le`.
  - Example `\label{ex:triv_nosubnilid}` (L1352): `isSubideal_exCSocISubbrace`,
    `subidealDefect_exCSocISubbrace`.
  - Example `\label{ex:D}` (L1446): `all_subbraces_isSubideal_exDBrace`,
    `exists_leftBrace_all_subbraces_isSubideal_not_solvable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

universe u

/-! ### 1. Subbrace–Ideal Join Characterization -/

section SupIdeal

variable {A : Type*} [SkewLeftBrace A]

/-- For a subbrace $C$ and an ideal $D$ of $A$, `C.supIdeal D` coincides with the lattice join
`C ⊔ D.toSubbrace`. -/
theorem supIdeal_eq_sup (C : Subbrace A) (D : Ideal A) : C.supIdeal D = C ⊔ D.toSubbrace := by
  refine le_antisymm ?_ (sup_le (fun _ hx ↦ AddSubgroup.mem_sup_left hx)
    (fun _ hx ↦ AddSubgroup.mem_sup_right hx))
  intro a ha
  obtain ⟨c, hc, d, hd, rfl⟩ :=
    (AddSubgroup.mem_sup_of_normal_right (s := C.toAddSubgroup) (t := D.toAddSubgroup)).mp ha
  exact (C ⊔ D.toSubbrace).add_mem'
    ((le_sup_left : C ≤ C ⊔ D.toSubbrace) hc) ((le_sup_right : D.toSubbrace ≤ C ⊔ D.toSubbrace) hd)

/-- Additive factorization of the join $C + D = \langle C, D \rangle$ of a subbrace $C$ and an
ideal $D$. -/
theorem mem_sup_ideal_iff_add {C : Subbrace A} {D : Ideal A} {a : A} :
    a ∈ C ⊔ D.toSubbrace ↔ ∃ c ∈ C, ∃ d ∈ D, c + d = a := by
  rw [← supIdeal_eq_sup, Subbrace.mem_supIdeal, AddSubgroup.mem_sup_of_normal_right]; rfl

/-- Multiplicative factorization of the join $C D = \langle C, D \rangle$ of a subbrace $C$ and an
ideal $D$. -/
theorem mem_sup_ideal_iff_mul {C : Subbrace A} {D : Ideal A} {a : A} :
    a ∈ C ⊔ D.toSubbrace ↔ ∃ c ∈ C, ∃ d ∈ D, c * d = a := by
  rw [mem_sup_ideal_iff_add]
  refine ⟨fun ⟨c, hc, d, hd, hEq⟩ ↦ ⟨c, hc, lambdaFun c⁻¹ d, D.lambdaFun_mem c⁻¹ hd, ?_⟩,
    fun ⟨c, hc, d, hd, hEq⟩ ↦ ⟨c, hc, lambdaFun c d, D.lambdaFun_mem c hd, ?_⟩⟩
  · rwa [← add_eq_mul_lambdaFun_inv]
  · rwa [← mul_eq_add_lambdaFun]

end SupIdeal

/-! ### 2. Ascendant Chains and Transfinite Upper Central Series Transport -/

section Transport

variable {A B : Type u} [SkewLeftBrace A] [SkewLeftBrace B]

private lemma mem_iSup_limit_subbrace' {X : Type*} [SkewLeftBrace X]
    {f : Ordinal.{u} → Subbrace X} (hmono : Monotone f) {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) {a : X} : a ∈ (⨆ α < o, f α) ↔ ∃ α < o, a ∈ f α := by
  let U : Subbrace X :=
    { carrier := {x : X | ∃ α < o, x ∈ f α}
      zero_mem' := ⟨0, ho.bot_lt, zero_mem _⟩
      add_mem' := fun ⟨α, hα, ha⟩ ⟨β, hβ, hb⟩ ↦
        ⟨max α β, max_lt hα hβ, add_mem (hmono (le_max_left _ _) ha) (hmono (le_max_right _ _) hb)⟩
      neg_mem' := fun ⟨α, hα, ha⟩ ↦ ⟨α, hα, neg_mem ha⟩
      mul_mem' := fun ⟨α, hα, ha⟩ ⟨β, hβ, hb⟩ ↦
        ⟨max α β, max_lt hα hβ, mul_mem (hmono (le_max_left _ _) ha) (hmono (le_max_right _ _) hb)⟩
      inv_mem' := fun ⟨α, hα, ha⟩ ↦ ⟨α, hα, inv_mem ha⟩ }
  have hEq : (⨆ α < o, f α) = U :=
    le_antisymm (iSup₂_le fun α hα _ hx ↦ ⟨α, hα, hx⟩)
      (fun _ ⟨α, hα, hx⟩ ↦ le_iSup₂ (f := fun α (_ : α < o) ↦ f α) α hα hx)
  exact SetLike.ext_iff.mp hEq a

/-- Restricting an ascending subbrace chain of length $\mu$ to a subbrace $S$ preserves the
ordinal length $\mu$. -/
theorem IsAscendingSubbraceChain.comap_subtype {C : Subbrace A} {μ : Ordinal.{u}}
    {f : Ordinal.{u} → Subbrace A} (hf : IsAscendingSubbraceChain C μ f) (S : Subbrace A) :
    IsAscendingSubbraceChain (C.comap S.subtype) μ (fun α ↦ (f α).comap S.subtype) := by
  obtain ⟨hmono, h0, hμ, hid, hlim⟩ := isAscendingSubbraceChain_iff.mp hf
  have hg : Monotone (fun α ↦ (f α).comap S.subtype) := fun _ _ h _ hx ↦ hmono h hx
  refine isAscendingSubbraceChain_iff.mpr ⟨hg, h0 ▸ rfl, by ext x; simp [hμ],
    fun α hα ↦ (hid α hα).comap S.subtype, fun o hoμ ho ↦ Subbrace.ext fun x ↦ ?_⟩
  rw [mem_iSup_limit_subbrace' hg ho]
  change x.1 ∈ f o ↔ ∃ α < o, x.1 ∈ f α
  rw [hlim o hoμ ho, mem_iSup_limit_subbrace' hmono ho]

/-- Pushing an ascending subbrace chain of length $\mu$ along a surjective homomorphism preserves
the ordinal length $\mu$. -/
theorem IsAscendingSubbraceChain.map_surjective {C : Subbrace A} {μ : Ordinal.{u}}
    {f : Ordinal.{u} → Subbrace A} (hf : IsAscendingSubbraceChain C μ f)
    {φ : SkewLeftBraceHom A B} (hφ : Function.Surjective φ) :
    IsAscendingSubbraceChain (C.map φ) μ (fun α ↦ (f α).map φ) := by
  obtain ⟨hmono, h0, hμ, hid, hlim⟩ := isAscendingSubbraceChain_iff.mp hf
  have hg : Monotone (fun α ↦ (f α).map φ) := fun _ _ h _ ⟨a, ha, e⟩ ↦ ⟨a, hmono h ha, e⟩
  refine isAscendingSubbraceChain_iff.mpr ⟨hg, h0 ▸ rfl, by
      ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ let ⟨a, e⟩ := hφ y; ⟨a, hμ ▸ Subbrace.mem_top a, e⟩⟩,
    fun α hα ↦ (hid α hα).map φ, fun o hoμ ho ↦ Subbrace.ext fun y ↦ ?_⟩
  rw [mem_iSup_limit_subbrace' hg ho]
  simp only [Subbrace.mem_map, hlim o hoμ ho, mem_iSup_limit_subbrace' hmono ho]
  exact ⟨fun ⟨a, ⟨α, hα, ha⟩, e⟩ ↦ ⟨α, hα, a, ha, e⟩, fun ⟨α, hα, a, ha, e⟩ ↦ ⟨a, ⟨α, hα, ha⟩, e⟩⟩

/-- Attainment of `ascendantLength C`: an ascendant subbrace admits an ascending subbrace chain
of length `ascendantLength C`. -/
theorem IsAscendant.exists_chain_ascendantLength {C : Subbrace A} (hC : IsAscendant C) :
    ∃ f : Ordinal.{u} → Subbrace A, IsAscendingSubbraceChain C (ascendantLength C) f := by
  rw [ascendantLength_def]
  exact csInf_mem (s := {μ : Ordinal.{u} | ∃ f, IsAscendingSubbraceChain C μ f})
    (isAscendant_iff.mp hC)

/-- Quotient correspondence for `transfiniteUpperCentral`: if $N \le \zeta_\alpha(A)$, then the
preimage of $\zeta_\beta(A / N)$ in $A$ is contained in $\zeta_{\alpha + \beta}(A)$. -/
theorem comap_transfiniteUpperCentral_le {N : Ideal A} {α : Ordinal.{u}}
    (hN : N ≤ transfiniteUpperCentral A α) (β : Ordinal.{u}) :
    (transfiniteUpperCentral (A ⧸ N.toAddSubgroup) β).comap (Ideal.Quotient.mk N) ≤
      transfiniteUpperCentral A (α + β) := by
  let q := Ideal.Quotient.mk N
  refine Ordinal.limitRecOn β
    (motive := fun β ↦ (transfiniteUpperCentral (A ⧸ N.toAddSubgroup) β).comap q ≤
      transfiniteUpperCentral A (α + β)) ?_ ?_ ?_
  · intro x hx
    rw [transfiniteUpperCentral_zero, Ideal.mem_comap, Ideal.mem_bot] at hx
    rw [add_zero]
    exact hN ((Ideal.Quotient.mk_eq_zero_iff N).mp hx)
  · intro γ ih x hx
    rw [Ideal.mem_comap, mem_transfiniteUpperCentral_add_one_iff] at hx
    rw [← add_assoc, mem_transfiniteUpperCentral_add_one_iff]
    refine ⟨fun b ↦ ih ?_, fun b ↦ ih ?_, fun b ↦ ih ?_⟩
    · rw [Ideal.mem_comap, q.map_star]; exact hx.1 (q b)
    · rw [Ideal.mem_comap, q.map_star]; exact hx.2.1 (q b)
    · rw [Ideal.mem_comap, q.map_sub, q.map_sub, q.map_add]; exact hx.2.2 (q b)
  · intro o ho ih x hx
    obtain ⟨γ, hγ, hxγ⟩ := (mem_transfiniteUpperCentral_limit_iff ho).mp hx
    exact transfiniteUpperCentral_mono (add_le_add_right hγ.le α) (ih γ hγ hxγ)

/-- Surjective skew left brace homomorphisms preserve $\zeta_\gamma(-) = \top$. -/
theorem transfiniteUpperCentral_eq_top_of_surjective {f : SkewLeftBraceHom A B}
    (hf : Function.Surjective f) {γ : Ordinal.{u}} (hA : transfiniteUpperCentral A γ = ⊤) :
    transfiniteUpperCentral B γ = ⊤ :=
  top_le_iff.mp <| le_trans
    (show (⊤ : Ideal B) ≤ (transfiniteUpperCentral A γ).map hf from
      fun b _ ↦ (Ideal.mem_map _ _).mpr (let ⟨a, ha⟩ := hf b; ⟨a, hA ▸ Ideal.mem_top a, ha⟩))
    (map_transfiniteUpperCentral_le hf γ)

end Transport

/-! ### 3. Theorem `\ref{produhypercentral}` (3): Ascendant Hypercentral + $B$-Hypercentral Ideal -/

section ProduHypercentral3

variable {E : Type u} [SkewLeftBrace E]

private lemma central_comm_facts {D₀ D₁ : Ideal E} (hcomm : idealCommutator D₁ D₀ = ⊥)
    {x d : E} (hx : x ∈ D₁) (hd : d ∈ D₀) :
    star x d = 0 ∧ star d x = 0 ∧ lambdaFun x d = d ∧ lambdaFun d x = x ∧ d + x = x + d := by
  have h1 : star x d = 0 := Ideal.mem_bot.mp (hcomm ▸ star_mem_idealCommutator_left hx hd)
  have h2 : star d x = 0 := Ideal.mem_bot.mp (hcomm ▸ star_mem_idealCommutator_right hx hd)
  have h3 : lambdaFun x d = d := sub_eq_zero.mp (by rw [← star_eq_lambdaFun_sub]; exact h1)
  have h4 : lambdaFun d x = x := sub_eq_zero.mp (by rw [← star_eq_lambdaFun_sub]; exact h2)
  have h5 : x + d - x - d = 0 := Ideal.mem_bot.mp (hcomm ▸ addComm_mem_idealCommutator hx hd)
  have h6 : d + x = x + d :=
    ((sub_add_cancel (x + d) x).symm.trans (congrArg (· + x) (sub_eq_zero.mp h5))).symm
  exact ⟨h1, h2, h3, h4, h6⟩

private lemma star_right_add_of_lambdaFun_eq {x c d : E} (h : lambdaFun x d = d) :
    star x (c + d) = star x c := by
  rw [star_eq_lambdaFun_sub, lambdaFun_add, h, star_eq_lambdaFun_sub, sub_eq_add_neg,
    sub_eq_add_neg, neg_add_rev, add_assoc, ← add_assoc d (-d), add_neg_cancel, zero_add]

private lemma star_left_mul_of_lambdaFun_eq {x c d : E} (h : lambdaFun d x = x) :
    star (c * d) x = star c x := by
  rw [star_eq_lambdaFun_sub, lambdaFun_mul, h, star_eq_lambdaFun_sub]

private lemma addComm_right_add_of_comm {x c d : E} (h : d + x = x + d) :
    x + (c + d) - x - (c + d) = x + c - x - c := by
  have hd : d + -x + -d = -x := by
    have h1 : -x + d = d + -x := by
      have := congrArg (fun z ↦ -x + z + -x) h
      simpa [add_assoc] using this
    rw [← h1, add_assoc, add_neg_cancel, add_zero]
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc]
  rw [← add_assoc d (-x), ← add_assoc (d + -x) (-d), hd]

private lemma add_conj_of_comm {x c d : E} (h : d + x = x + d) :
    (c + d) + x + -(c + d) = c + x + -c := by
  have hd : d + x + -d = x := by rw [h, add_assoc, add_neg_cancel, add_zero]
  simp only [neg_add_rev, add_assoc]
  rw [← add_assoc d x, ← add_assoc (d + x) (-d), hd]

private lemma inf_subbrace_central_isIdeal {C : Subbrace E} {D₀ D₁ : Ideal E}
    (hcomm : idealCommutator D₁ D₀ = ⊥) (hsup : C ⊔ D₀.toSubbrace = ⊤) :
    (C ⊓ D₁.toSubbrace).IsIdeal := by
  rw [Subbrace.isIdeal_iff_star_mem, Subbrace.isStrongLeftIdeal_iff, Subbrace.isLeftIdeal_iff]
  refine ⟨⟨fun e x ⟨hxC, hxD⟩ ↦ ?_, ⟨fun x ⟨hxC, hxD⟩ e ↦ ?_⟩⟩, fun x ⟨hxC, hxD⟩ e ↦ ?_⟩
  · obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup_ideal_iff_mul.mp (hsup ▸ Subbrace.mem_top e)
    have ⟨_, _, _, hld, _⟩ := central_comm_facts hcomm hxD hd
    rw [lambdaFun_mul, hld]
    exact ⟨C.lambdaFun_mem hc hxC, D₁.lambdaFun_mem c hxD⟩
  · obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup_ideal_iff_add.mp (hsup ▸ Subbrace.mem_top e)
    have ⟨_, _, _, _, hcd⟩ := central_comm_facts hcomm hxD hd
    rw [Subbrace.mem_toAddSubgroup, add_conj_of_comm hcd]
    exact ⟨C.add_mem' (C.add_mem' hc hxC) (C.neg_mem' hc), D₁.add_conj_mem hxD c⟩
  · obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup_ideal_iff_add.mp (hsup ▸ Subbrace.mem_top e)
    have ⟨_, _, hlx, _, _⟩ := central_comm_facts hcomm hxD hd
    rw [star_right_add_of_lambdaFun_eq hlx]
    exact ⟨C.star_mem hxC hc, D₁.star_mem_right hxD c⟩

/-- Sub-step A of Theorem `\ref{produhypercentral}` (3): if $D_1 \le D_0$ with $[D_1, D_0]^E = 0$,
$E = C + D_0$, and $\zeta_\gamma(C) = C$, then $C \cap D_1 \le \zeta_\gamma(E)$. -/
private lemma inf_le_transfiniteUpperCentral_of_hypercentral {C : Subbrace E} {D₀ D₁ : Ideal E}
    (hcomm : idealCommutator D₁ D₀ = ⊥) (hsup : C ⊔ D₀.toSubbrace = ⊤) {γ : Ordinal.{u}}
    (hC : transfiniteUpperCentral C γ = ⊤) :
    C ⊓ D₁.toSubbrace ≤ (transfiniteUpperCentral E γ).toSubbrace := by
  have hstep : ∀ α : Ordinal.{u},
      (transfiniteUpperCentral C α).toSubbrace.map C.subtype ⊓ D₁.toSubbrace ≤
        (transfiniteUpperCentral E α).toSubbrace := fun α ↦
    Ordinal.limitRecOn α
      (motive := fun α ↦ (transfiniteUpperCentral C α).toSubbrace.map C.subtype ⊓ D₁.toSubbrace ≤
        (transfiniteUpperCentral E α).toSubbrace)
      (by
        rintro x ⟨hxC, _⟩
        obtain ⟨c, hc, rfl⟩ := Subbrace.mem_map.mp hxC
        rw [Ideal.mem_toSubbrace, transfiniteUpperCentral_zero, Ideal.mem_bot] at hc
        rw [hc, C.subtype.map_zero, transfiniteUpperCentral_zero]; exact zero_mem _)
      (fun β ih x ⟨hxC, hxD⟩ ↦ by
        obtain ⟨c, hc, rfl⟩ := Subbrace.mem_map.mp hxC
        rw [Ideal.mem_toSubbrace, mem_transfiniteUpperCentral_add_one_iff]
        rw [Ideal.mem_toSubbrace, mem_transfiniteUpperCentral_add_one_iff] at hc
        refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
        · obtain ⟨c', hc', d, hd, rfl⟩ := mem_sup_ideal_iff_add.mp (hsup ▸ Subbrace.mem_top e)
          have ⟨_, _, hlx, _, _⟩ := central_comm_facts hcomm hxD hd
          rw [star_right_add_of_lambdaFun_eq hlx]
          exact ih ⟨Subbrace.mem_map.mpr ⟨star c ⟨c', hc'⟩, hc.1 ⟨c', hc'⟩, rfl⟩,
            D₁.star_mem_right hxD c'⟩
        · obtain ⟨c', hc', d, hd, rfl⟩ := mem_sup_ideal_iff_mul.mp (hsup ▸ Subbrace.mem_top e)
          have ⟨_, _, _, hld, _⟩ := central_comm_facts hcomm hxD hd
          rw [star_left_mul_of_lambdaFun_eq hld]
          exact ih ⟨Subbrace.mem_map.mpr ⟨star ⟨c', hc'⟩ c, hc.2.1 ⟨c', hc'⟩, rfl⟩,
            D₁.star_mem_left c' hxD⟩
        · obtain ⟨c', hc', d, hd, rfl⟩ := mem_sup_ideal_iff_add.mp (hsup ▸ Subbrace.mem_top e)
          have ⟨_, _, _, _, hcd⟩ := central_comm_facts hcomm hxD hd
          rw [addComm_right_add_of_comm hcd]
          exact ih ⟨Subbrace.mem_map.mpr ⟨c + ⟨c', hc'⟩ - c - ⟨c', hc'⟩, hc.2.2 ⟨c', hc'⟩, rfl⟩,
            idealCommutator_le_left D₁ ⊤ (addComm_mem_idealCommutator hxD (Ideal.mem_top c'))⟩)
      (fun o ho ih x ⟨hxC, hxD⟩ ↦ by
        obtain ⟨c, hc, rfl⟩ := Subbrace.mem_map.mp hxC
        obtain ⟨β, hβ, hcβ⟩ := (mem_transfiniteUpperCentral_limit_iff ho).mp hc
        exact transfiniteUpperCentral_mono hβ.le
          (ih β hβ ⟨Subbrace.mem_map.mpr ⟨c, hcβ, rfl⟩, hxD⟩))
  intro x ⟨hxC, hxD⟩
  exact hstep γ ⟨Subbrace.mem_map.mpr ⟨⟨x, hxC⟩, hC ▸ Ideal.mem_top _, rfl⟩, hxD⟩

/-- Sub-step B of Theorem `\ref{produhypercentral}` (3): if $D_1 \le D_0$ with $[D_1, D_0]^E = 0$,
$E = C + D_0$, $C \cap D_1 = 0$, and $C$ admits an ascending subbrace chain of length $\mu$ in
$E$, then $D_1 \le \zeta_\mu(E)$. -/
private lemma le_transfiniteUpperCentral_of_disjoint_ascendant {C : Subbrace E} {D₀ D₁ : Ideal E}
    (hcomm : idealCommutator D₁ D₀ = ⊥) (hsup : C ⊔ D₀.toSubbrace = ⊤)
    (hdisj : C ⊓ D₁.toSubbrace = ⊥) {μ : Ordinal.{u}} {f : Ordinal.{u} → Subbrace E}
    (hf : IsAscendingSubbraceChain C μ f) :
    D₁ ≤ transfiniteUpperCentral E μ := by
  obtain ⟨hmono, h0, hμ, hid, hlim⟩ := isAscendingSubbraceChain_iff.mp hf
  have hstep : ∀ β : Ordinal.{u}, β ≤ μ →
      f β ⊓ D₁.toSubbrace ≤ (transfiniteUpperCentral E β).toSubbrace := fun β ↦
    Ordinal.limitRecOn β
      (motive := fun β ↦ β ≤ μ → f β ⊓ D₁.toSubbrace ≤ (transfiniteUpperCentral E β).toSubbrace)
      (fun _ x hx ↦ by
        rw [h0, hdisj] at hx; rw [Subbrace.mem_bot.mp hx, transfiniteUpperCentral_zero]
        exact zero_mem _)
      (fun α ih hα1 x ⟨hx1, hxD⟩ ↦ by
        have hα : α < μ := lt_of_lt_of_le (Order.lt_succ α) hα1
        have hCα : C ≤ f α := h0 ▸ hmono bot_le
        obtain ⟨_, hconj, hlam, hstar⟩ := isIdealIn_iff_mem.mp (hid α hα)
        rw [Ideal.mem_toSubbrace, mem_transfiniteUpperCentral_add_one_iff]
        refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
        · obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup_ideal_iff_add.mp (hsup ▸ Subbrace.mem_top e)
          have ⟨_, _, hlx, _, _⟩ := central_comm_facts hcomm hxD hd
          rw [star_right_add_of_lambdaFun_eq hlx]
          have hmem : star x c ∈ f α := by
            rw [star_eq_lambdaFun_sub, sub_eq_add_neg]
            exact (f α).add_mem' (hlam x hx1 c (hCα hc)) ((f α).neg_mem' (hCα hc))
          exact ih hα.le ⟨hmem, D₁.star_mem_right hxD c⟩
        · obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup_ideal_iff_mul.mp (hsup ▸ Subbrace.mem_top e)
          have ⟨_, _, _, hld, _⟩ := central_comm_facts hcomm hxD hd
          rw [star_left_mul_of_lambdaFun_eq hld]
          exact ih hα.le ⟨hstar c (hCα hc) x hx1, D₁.star_mem_left c hxD⟩
        · obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup_ideal_iff_add.mp (hsup ▸ Subbrace.mem_top e)
          have ⟨_, _, _, _, hcd⟩ := central_comm_facts hcomm hxD hd
          rw [addComm_right_add_of_comm hcd]
          have hmemα : x + c - x - c ∈ f α := by
            rw [sub_eq_add_neg, sub_eq_add_neg]
            exact (f α).add_mem' (hconj c (hCα hc) x hx1) ((f α).neg_mem' (hCα hc))
          exact ih hα.le ⟨hmemα,
            idealCommutator_le_left D₁ ⊤ (addComm_mem_idealCommutator hxD (Ideal.mem_top c))⟩)
      (fun o ho ih hoμ x ⟨hxo, hxD⟩ ↦ by
        have hxo' : x ∈ (⨆ α < o, f α) := hlim o hoμ ho ▸ hxo
        obtain ⟨α, hα, hxα⟩ := (mem_iSup_limit_subbrace' hmono ho).mp hxo'
        exact transfiniteUpperCentral_mono hα.le (ih α hα (hα.le.trans hoμ) ⟨hxα, hxD⟩))
  intro x hx
  exact hstep μ le_rfl ⟨hμ ▸ Subbrace.mem_top x, hx⟩

/-- **Single-step central-ideal lemma (Theorem `\ref{produhypercentral}` (3), L1065)**: if
$D_1 \le D_0$ are ideals of $E$ with $[D_1, D_0]^E = 0$, $E = C + D_0$, $\zeta_\gamma(C) = C$,
and $C$ admits an ascending subbrace chain of length $\mu$ in $E$, then
$D_1 \le \zeta_{\gamma + \mu}(E)$. -/
theorem le_transfiniteUpperCentral_of_central_ideal_sup {C : Subbrace E} {D₀ D₁ : Ideal E}
    (hcomm : idealCommutator D₁ D₀ = ⊥) (hsup : C ⊔ D₀.toSubbrace = ⊤) {γ μ : Ordinal.{u}}
    (hC : transfiniteUpperCentral C γ = ⊤) {f : Ordinal.{u} → Subbrace E}
    (hf : IsAscendingSubbraceChain C μ f) :
    D₁ ≤ transfiniteUpperCentral E (γ + μ) := by
  let N : Ideal E := Ideal.ofSubbrace (C ⊓ D₁.toSubbrace) (inf_subbrace_central_isIdeal hcomm hsup)
  have hN_le : N ≤ transfiniteUpperCentral E γ :=
    inf_le_transfiniteUpperCentral_of_hypercentral hcomm hsup hC
  let q := Ideal.Quotient.mk N
  let hq := Ideal.Quotient.mk_surjective N
  let C' : Subbrace (E ⧸ N.toAddSubgroup) := C.map q
  let D₀' : Ideal (E ⧸ N.toAddSubgroup) := D₀.map hq
  let D₁' : Ideal (E ⧸ N.toAddSubgroup) := D₁.map hq
  have hcomm' : idealCommutator D₁' D₀' = ⊥ := by
    rw [← map_idealCommutator hq, hcomm, eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩; rw [Ideal.mem_bot.mp ha, q.map_zero]; exact zero_mem _
  have hsup' : C' ⊔ D₀'.toSubbrace = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨e, rfl⟩ := hq y
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup_ideal_iff_add.mp (hsup ▸ Subbrace.mem_top e)
    rw [q.map_add]
    exact (C' ⊔ D₀'.toSubbrace).add_mem'
      ((le_sup_left : C' ≤ C' ⊔ D₀'.toSubbrace) (Subbrace.mem_map.mpr ⟨c, hc, rfl⟩))
      ((le_sup_right : D₀'.toSubbrace ≤ C' ⊔ D₀'.toSubbrace)
        ((Ideal.mem_map _ _).mpr ⟨d, hd, rfl⟩))
  have hdisj' : C' ⊓ D₁'.toSubbrace = ⊥ := eq_bot_iff.mpr fun y ⟨⟨c, hc, hce⟩, ⟨d, hd, hde⟩⟩ ↦ by
    have hdiff : -c + d ∈ N := (Ideal.Quotient.mk_eq_zero_iff N).mp (by
      rw [q.map_add, q.map_neg, hce, hde, neg_add_cancel])
    have hdC : d ∈ C := by
      have := C.add_mem' hc hdiff.1
      rwa [add_neg_cancel_left] at this
    rw [Subbrace.mem_bot, ← hde]
    exact (Ideal.Quotient.mk_eq_zero_iff N).mpr ⟨hdC, hd⟩
  have hD₁'_le : D₁' ≤ transfiniteUpperCentral (E ⧸ N.toAddSubgroup) μ :=
    le_transfiniteUpperCentral_of_disjoint_ascendant hcomm' hsup' hdisj' (hf.map_surjective hq)
  intro x hx
  exact comap_transfiniteUpperCentral_le hN_le μ (hD₁'_le ⟨x, hx, rfl⟩)

end ProduHypercentral3

/-! ### 4. Theorem `\ref{produhypercentral}` (3) and (2) -/

section MainTheorems

variable {A : Type u} [SkewLeftBrace A]

private theorem transfiniteUpperCentral_sup_ideal_eq_top {C : Subbrace A} {D : Ideal A}
    {γ μ δ : Ordinal.{u}} {f : Ordinal.{u} → Subbrace A} {g : Ordinal.{u} → Ideal A}
    (hf : IsAscendingSubbraceChain C μ f) (hC : transfiniteUpperCentral C γ = ⊤)
    (hg : IsBHypercentralChain D δ g) :
    transfiniteUpperCentral (C ⊔ D.toSubbrace : Subbrace A) ((γ + μ) * δ + γ) = ⊤ := by
  let E : Subbrace A := C ⊔ D.toSubbrace
  let C_E : Subbrace E := C.comap E.subtype
  let D_E : Ideal E := D.comap E.subtype
  let g_E : Ordinal.{u} → Ideal E := fun β ↦ (g β).comap E.subtype
  obtain ⟨hg_mono, hg0, hgδ, hg_step, hg_lim⟩ := isBHypercentralChain_iff.mp hg
  have hsup_E : C_E ⊔ D_E.toSubbrace = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨c, hc, d, hd, hEq⟩ := mem_sup_ideal_iff_add.mp x.2
    have hcE : c ∈ E := (le_sup_left : C ≤ E) hc
    have hdE : d ∈ E := (le_sup_right : D.toSubbrace ≤ E) hd
    have hx : x = ⟨c, hcE⟩ + ⟨d, hdE⟩ := Subtype.ext hEq.symm
    rw [hx]
    exact (C_E ⊔ D_E.toSubbrace).add_mem'
      ((le_sup_left : C_E ≤ C_E ⊔ D_E.toSubbrace) hc)
      ((le_sup_right : D_E.toSubbrace ≤ C_E ⊔ D_E.toSubbrace) hd)
  let φC : SkewLeftBraceHom C C_E :=
    { toFun := fun c ↦ ⟨⟨c.1, (le_sup_left : C ≤ E) c.2⟩, c.2⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hφC_surj : Function.Surjective φC := fun ⟨⟨x, _⟩, hxC⟩ ↦ ⟨⟨x, hxC⟩, rfl⟩
  have hCE_hyp : transfiniteUpperCentral C_E γ = ⊤ :=
    transfiniteUpperCentral_eq_top_of_surjective hφC_surj hC
  have hCE_asc : IsAscendingSubbraceChain C_E μ (fun α ↦ (f α).comap E.subtype) :=
    hf.comap_subtype E
  have hgE_le : ∀ β : Ordinal.{u}, β ≤ δ →
      g_E β ≤ transfiniteUpperCentral E ((γ + μ) * β) := fun β ↦
    Ordinal.limitRecOn β
      (motive := fun β ↦ β ≤ δ → g_E β ≤ transfiniteUpperCentral E ((γ + μ) * β))
      (fun _ x hx ↦ by
        rw [Ideal.mem_comap, Subbrace.subtype_apply, hg0, Ideal.mem_bot] at hx
        rw [show x = 0 from Subtype.ext hx, MulZeroClass.mul_zero, transfiniteUpperCentral_zero]
        exact zero_mem _)
      (fun α ih hα1 ↦ by
        have hα : α < δ := lt_of_lt_of_le (Order.lt_succ α) hα1
        let N : Ideal E := g_E α
        have hN_le : N ≤ transfiniteUpperCentral E ((γ + μ) * α) := ih hα.le
        let q := Ideal.Quotient.mk N
        let hq := Ideal.Quotient.mk_surjective N
        let C_Q : Subbrace (E ⧸ N.toAddSubgroup) := C_E.map q
        let D₀_Q : Ideal (E ⧸ N.toAddSubgroup) := D_E.map hq
        let D₁_Q : Ideal (E ⧸ N.toAddSubgroup) := (g_E (α + 1)).map hq
        have hcomm_E : idealCommutator (g_E (α + 1)) D_E ≤ N := by
          rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff,
            addCommSubgroup_le_iff]
          exact ⟨fun x hx y hy ↦ hg_step α hα (star_mem_idealCommutator_left hx hy),
            fun y hy x hx ↦ hg_step α hα (star_mem_idealCommutator_right hx hy),
            fun x hx y hy ↦ hg_step α hα (addComm_mem_idealCommutator hx hy)⟩
        have hcomm_Q : idealCommutator D₁_Q D₀_Q = ⊥ := by
          rw [← map_idealCommutator hq, eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          exact Ideal.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff N).mpr (hcomm_E hx))
        have hsup_Q : C_Q ⊔ D₀_Q.toSubbrace = ⊤ := eq_top_iff.mpr fun y _ ↦ by
          obtain ⟨e, rfl⟩ := hq y
          obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup_ideal_iff_add.mp (hsup_E ▸ Subbrace.mem_top e)
          rw [q.map_add]
          exact (C_Q ⊔ D₀_Q.toSubbrace).add_mem'
            ((le_sup_left : C_Q ≤ C_Q ⊔ D₀_Q.toSubbrace) (Subbrace.mem_map.mpr ⟨c, hc, rfl⟩))
            ((le_sup_right : D₀_Q.toSubbrace ≤ C_Q ⊔ D₀_Q.toSubbrace)
              ((Ideal.mem_map _ _).mpr ⟨d, hd, rfl⟩))
        let ψ : SkewLeftBraceHom C_E C_Q :=
          { toFun := fun x ↦ ⟨q x.1, Subbrace.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            map_zero' := Subtype.ext q.map_zero
            map_add' := fun x y ↦ Subtype.ext (q.map_add x.1 y.1)
            map_one' := Subtype.ext q.map_one
            map_mul' := fun x y ↦ Subtype.ext (q.map_mul x.1 y.1) }
        have hψ_surj : Function.Surjective ψ := fun ⟨_, x, hx, hEq⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hEq⟩
        have hD₁_Q : D₁_Q ≤ transfiniteUpperCentral (E ⧸ N.toAddSubgroup) (γ + μ) :=
          le_transfiniteUpperCentral_of_central_ideal_sup hcomm_Q hsup_Q
            (transfiniteUpperCentral_eq_top_of_surjective hψ_surj hCE_hyp)
            (hCE_asc.map_surjective hq)
        have hmul : (γ + μ) * α + (γ + μ) = (γ + μ) * (α + 1) := by
          rw [_root_.mul_add, mul_one]
        intro x hx
        rw [← hmul]
        exact comap_transfiniteUpperCentral_le hN_le (γ + μ)
          (hD₁_Q ((Ideal.mem_map _ _).mpr ⟨x, hx, rfl⟩)))
      (fun o ho ih hoδ x hx ↦ by
        have hx' : x.1 ∈ sSup {K : Ideal A | ∃ β < o, K = g β} := hg_lim o hoδ ho ▸ hx
        obtain ⟨β, hβ, hxβ⟩ := (mem_sSup_limit_ideal_iff hg_mono ho).mp hx'
        exact transfiniteUpperCentral_mono (mul_le_mul_right hβ.le (γ + μ))
          (ih β hβ (hβ.le.trans hoδ) hxβ))
  have hDE_le : D_E ≤ transfiniteUpperCentral E ((γ + μ) * δ) := by
    have h := hgE_le δ le_rfl
    rwa [show g_E δ = D_E by simp [g_E, D_E, hgδ]] at h
  let qD : SkewLeftBraceHom C_E (E ⧸ D_E.toAddSubgroup) :=
    (Ideal.Quotient.mk D_E).comp C_E.subtype
  have hqD_surj : Function.Surjective qD := fun y ↦ by
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective D_E y
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup_ideal_iff_add.mp (hsup_E ▸ Subbrace.mem_top e)
    refine ⟨⟨c, hc⟩, ?_⟩
    change Ideal.Quotient.mk D_E c = Ideal.Quotient.mk D_E (c + d)
    rw [(Ideal.Quotient.mk D_E).map_add, (Ideal.Quotient.mk_eq_zero_iff D_E).mpr hd, add_zero]
  have hQ_hyp : transfiniteUpperCentral (E ⧸ D_E.toAddSubgroup) γ = ⊤ :=
    transfiniteUpperCentral_eq_top_of_surjective hqD_surj hCE_hyp
  exact top_le_iff.mp fun x _ ↦
    comap_transfiniteUpperCentral_le hDE_le γ (hQ_hyp ▸ Ideal.mem_top (Ideal.Quotient.mk D_E x))

/-- **Theorem `\ref{produhypercentral}` (3)** (L1051–1068): if $C$ is an ascendant hypercentral
subbrace of $A$ (of ascendant length $\mu$ and hypercentral length $\gamma$) and $D$ is a
$B$-hypercentral ideal of $A$ (of length $\delta$), then $C + D$ is hypercentral of length at
most $(\gamma + \mu)\delta + \gamma$. -/
theorem isHypercentral_sup_ideal_and_length_le {C : Subbrace A} {D : Ideal A}
    (hCasc : IsAscendant C) (hChyp : IsHypercentral C) (hDhyp : IsBHypercentral D) :
    IsHypercentral (C ⊔ D.toSubbrace : Subbrace A) ∧
      hypercentralLength (C ⊔ D.toSubbrace : Subbrace A) ≤
        (hypercentralLength C + ascendantLength C) * bHypercentralLength D +
          hypercentralLength C := by
  obtain ⟨f, hf⟩ := hCasc.exists_chain_ascendantLength
  obtain ⟨g, hg⟩ := (transfiniteUpperBCentral_eq_self_iff_exists_chain D _).mp
    (transfiniteUpperBCentral_bHypercentralLength_eq_self hDhyp)
  have htop := transfiniteUpperCentral_sup_ideal_eq_top hf
    (transfiniteUpperCentral_hypercentralLength_eq_top hChyp) hg
  refine ⟨isHypercentral_iff_hypercenter_eq_top.mpr
      (top_le_iff.mp (htop ▸ transfiniteUpperCentral_le_hypercenter _)), ?_⟩
  rw [hypercentralLength_eq_sInf_transfiniteUpperCentral]
  exact csInf_le' (s := {α : Ordinal.{u} | transfiniteUpperCentral (C ⊔ D.toSubbrace : Subbrace A)
    α = ⊤}) htop

/-- **Theorem `\ref{produhypercentral}` (3)** (hypercentrality): $C + D$ is hypercentral. -/
theorem isHypercentral_sup_ideal {C : Subbrace A} {D : Ideal A}
    (hCasc : IsAscendant C) (hChyp : IsHypercentral C) (hDhyp : IsBHypercentral D) :
    IsHypercentral (C ⊔ D.toSubbrace : Subbrace A) :=
  (isHypercentral_sup_ideal_and_length_le hCasc hChyp hDhyp).1

/-- **Theorem `\ref{produhypercentral}` (3)** (ordinal length bound): the hypercentral length of
$C + D$ is at most $(\gamma + \mu)\delta + \gamma$. -/
theorem hypercentralLength_sup_ideal_le {C : Subbrace A} {D : Ideal A}
    (hCasc : IsAscendant C) (hChyp : IsHypercentral C) (hDhyp : IsBHypercentral D) :
    hypercentralLength (C ⊔ D.toSubbrace : Subbrace A) ≤
      (hypercentralLength C + ascendantLength C) * bHypercentralLength D +
        hypercentralLength C :=
  (isHypercentral_sup_ideal_and_length_le hCasc hChyp hDhyp).2

/-- **Theorem `\ref{produhypercentral}` (2)** (L1047, L1071): if $C$ is a centrally nilpotent
subideal of $A$ (of defect $n$ and class $c$) and $D$ is a $B$-centrally nilpotent ideal of $A$
(of class $d$), then $C + D$ is centrally nilpotent of class at most $(c + n)d + c$. -/
theorem isCentrallyNilpotent_sup_ideal_and_class_le {C : Subbrace A} {D : Ideal A}
    (hCsub : IsSubideal C) [IsCentrallyNilpotent C] (hDnil : IsBCentrallyNilpotent D) :
    IsCentrallyNilpotent (C ⊔ D.toSubbrace : Subbrace A) ∧
      centralNilpotencyClass (C ⊔ D.toSubbrace : Subbrace A) ≤
        (centralNilpotencyClass C + subidealDefect C) * bCentralNilpotencyClass D +
          centralNilpotencyClass C := by
  have hChyp : IsHypercentral C := isCentrallyNilpotent_isHypercentral
  have hγ_le : hypercentralLength C ≤ (centralNilpotencyClass C : Ordinal.{u}) := by
    rw [hypercentralLength_eq_sInf_transfiniteUpperCentral]
    exact csInf_le' (s := {α : Ordinal.{u} | transfiniteUpperCentral C α = ⊤})
      (show transfiniteUpperCentral C (centralNilpotencyClass C : Ordinal.{u}) = ⊤ by
        rw [transfiniteUpperCentral_natCast]
        exact upperCentralSeries_centralNilpotencyClass_eq_top)
  have hDhyp := hDnil.isBHypercentral
  have ⟨hEhyp, hElen⟩ :=
    isHypercentral_sup_ideal_and_length_le hCsub.isAscendant hChyp hDhyp.1
  have hord : hypercentralLength (C ⊔ D.toSubbrace : Subbrace A) ≤
      (((centralNilpotencyClass C + subidealDefect C) * bCentralNilpotencyClass D +
        centralNilpotencyClass C : ℕ) : Ordinal.{u}) := by
    refine hElen.trans ?_
    rw [hCsub.ascendantLength_eq_subidealDefect]
    push_cast
    exact add_le_add (mul_le_mul' (add_le_add_left hγ_le _) hDhyp.2) hγ_le
  have htop : upperCentralSeries (C ⊔ D.toSubbrace : Subbrace A)
      ((centralNilpotencyClass C + subidealDefect C) * bCentralNilpotencyClass D +
        centralNilpotencyClass C) = ⊤ := by
    rw [← transfiniteUpperCentral_natCast]
    exact top_le_iff.mp (transfiniteUpperCentral_hypercentralLength_eq_top hEhyp ▸
      transfiniteUpperCentral_mono hord)
  exact ⟨(isCentrallyNilpotent_iff _).mpr ⟨_, htop⟩,
    centralNilpotencyClass_le_of_upperCentralSeries_eq_top htop⟩

/-- **Theorem `\ref{produhypercentral}` (2)** (central nilpotency): $C + D$ is centrally
nilpotent. -/
theorem isCentrallyNilpotent_sup_ideal {C : Subbrace A} {D : Ideal A}
    (hCsub : IsSubideal C) [IsCentrallyNilpotent C] (hDnil : IsBCentrallyNilpotent D) :
    IsCentrallyNilpotent (C ⊔ D.toSubbrace : Subbrace A) :=
  (isCentrallyNilpotent_sup_ideal_and_class_le hCsub hDnil).1

/-- **Theorem `\ref{produhypercentral}` (2)** (class bound): the central nilpotency class of
$C + D$ is at most $(c + n)d + c$. -/
theorem centralNilpotencyClass_sup_ideal_le {C : Subbrace A} {D : Ideal A}
    (hCsub : IsSubideal C) [IsCentrallyNilpotent C] (hDnil : IsBCentrallyNilpotent D) :
    centralNilpotencyClass (C ⊔ D.toSubbrace : Subbrace A) ≤
      (centralNilpotencyClass C + subidealDefect C) * bCentralNilpotencyClass D +
        centralNilpotencyClass C :=
  (isCentrallyNilpotent_sup_ideal_and_class_le hCsub hDnil).2

end MainTheorems

/-! ### 5. Direct `IsSubideal` Bridges for Examples C and D -/

section ExampleBridges

/-- **Example `\ref{ex:triv_nosubnilid}` (L1352)**: $\mathrm{Soc}(I)$ is a subideal of
`ExCBrace` (via the chain $\mathrm{Soc}(I) \trianglelefteq I \trianglelefteq B$). -/
theorem isSubideal_exCSocISubbrace : IsSubideal exCSocISubbrace := by
  let f : Fin 3 → Subbrace ExCBrace
    | ⟨0, _⟩ => exCSocISubbrace
    | ⟨1, _⟩ => exCI.toSubbrace
    | ⟨2, _⟩ => ⊤
  rw [isSubideal_iff]
  refine ⟨2, f, rfl, rfl, fun i ↦ ?_⟩
  fin_cases i
  · exact isIdealIn_iff.mpr ⟨exCSocISubbrace_le_exCI, isIdeal_exCSocISubbrace_comap_exCI⟩
  · exact isIdealIn_top_iff.mpr exCI.isIdeal_toSubbrace

/-- **Example `\ref{ex:triv_nosubnilid}` (L1352)**: $\mathrm{Soc}(I)$ has exact subideal defect
$2$ in `ExCBrace`. -/
theorem subidealDefect_exCSocISubbrace : subidealDefect exCSocISubbrace = 2 := by
  have hle : subidealDefect exCSocISubbrace ≤ 2 := by
    let f : Fin 3 → Subbrace ExCBrace
      | ⟨0, _⟩ => exCSocISubbrace
      | ⟨1, _⟩ => exCI.toSubbrace
      | ⟨2, _⟩ => ⊤
    rw [subidealDefect_def]
    exact Nat.sInf_le ⟨f, rfl, rfl, fun i ↦ by
      fin_cases i
      · exact isIdealIn_iff.mpr ⟨exCSocISubbrace_le_exCI, isIdeal_exCSocISubbrace_comap_exCI⟩
      · exact isIdealIn_top_iff.mpr exCI.isIdeal_toSubbrace⟩
  have hne0 : subidealDefect exCSocISubbrace ≠ 0 := fun h0 ↦ by
    have htop := idealClosureSeries_subidealDefect exCSocISubbrace isSubideal_exCSocISubbrace
    rw [h0, Nat.cast_zero, idealClosureSeries_zero] at htop
    exact not_isIdeal_exCSocISubbrace (htop ▸ (⊤ : Ideal ExCBrace).isIdeal_toSubbrace)
  have hne1 : subidealDefect exCSocISubbrace ≠ 1 := fun h1 ↦ by
    have hcl := idealClosureSeries_subidealDefect exCSocISubbrace isSubideal_exCSocISubbrace
    rw [h1, Nat.cast_one, idealClosureSeries_one] at hcl
    exact not_isIdeal_exCSocISubbrace (hcl ▸ (Ideal.closure _).isIdeal_toSubbrace)
  omega

/-- **Example `\ref{ex:D}` (L1446)**: every subbrace of `ExDBrace` is a subideal (`IsSubideal`). -/
theorem all_subbraces_isSubideal_exDBrace : ∀ S : Subbrace ExDBrace, IsSubideal S := fun S ↦
  let ⟨n, f, h0, hlast, hstep⟩ := all_subbraces_subideal_chain_exDBrace S
  isSubideal_iff.mpr ⟨n, f, h0, hlast, fun i ↦ isIdealIn_iff.mpr (hstep i)⟩

/-- **Headline theorem (Example `\ref{ex:D}`, `IsSubideal` form, L1355–1447)**: there exists a
finite classical left brace $A$ of order $32$ in which every subbrace is a subideal, yet $A$ is
neither solvable nor centrally nilpotent. -/
theorem exists_leftBrace_all_subbraces_isSubideal_not_solvable :
    ∃ (A : Type) (_ : LeftBrace A),
      Nat.card A = 32 ∧ (∀ S : Subbrace A, IsSubideal S) ∧
        ¬ IsSolvable A ∧ ¬ IsCentrallyNilpotent A :=
  ⟨ExDBrace, inferInstance, card_exDBrace, all_subbraces_isSubideal_exDBrace,
    not_isSolvable_exDBrace, not_isCentrallyNilpotent_exDBrace⟩

end ExampleBridges

end Papers.arxiv_2310_07474
