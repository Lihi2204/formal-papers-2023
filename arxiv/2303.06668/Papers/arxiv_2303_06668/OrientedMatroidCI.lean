module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06668.DependenceEquiv
public import Papers.arxiv_2303_06668.OrientedMatroid

/-!
# Oriented Matroids as Oriented Conditional Independence Structures

This module formalizes Section 3 of Chen (`arXiv:2303.06668`, lines 218–322):
1. `OrientedCIStructure` and its zero-support CI-structure `zeroSupportCIStructure`.
2. `orientedCI ℳ` (`σ_ℳ`) and Lemma `\label{welldefomci}` (`orientedMatroid_circuit_sign_mul_eq`).
3. Axioms `(OCI1)–(OCI5)` (`IsOrientedMatroidCI`), the 4-element Grassmann–Plücker CI condition
   `(OCI6)` (`IsFullOrientedMatroidCI`), and forward verification for `orientedCI ℳ`.
4. The circuit signature `\eqref{circuitsignature}` (`circuitSignatureOfCI`), modular elimination,
   `orientedMatroidOfCI`, and `orientedMatroidCIBijection` (Theorem `\label{circuitsignature}`).
5. Discrepancy witnesses (`exists_ne_orientedMatroid_orientedCI_eq` on `Fin 1` and
   `erratum_exists_isOrientedMatroidCI_not_orientedCI` on `Fin 4`).

## Source correspondence

- `matroidci.tex` line 219: `OrientedCIStructure`, `zeroSupportCIStructure`.
- `matroidci.tex` lines 234–241: `orientedMatroid_circuit_sign_mul_eq`, `orientedCI`.
- `matroidci.tex` lines 244–322: `(OCI1)–(OCI5)`, `(OCI6)`, `circuitSignatureOfCI`,
  `orientedMatroidOfCI`, `orientedMatroidCIBijection`.

## Formalization notes

Two discrepancies in lines 244–261: (1) uniqueness omits looplessness
(`exists_ne_orientedMatroid_orientedCI_eq`); (2) `(OCI1)–(OCI5)` alone do not suffice because
line 317 has a sign slip (`erratum_exists_isOrientedMatroidCI_not_orientedCI`), repaired sharply by
adding `(OCI6)`. See `README.md#formalization-notes`.
-/

public section

open Set Matroid

namespace Papers.arxiv_2303_06668

/-! ### 1. Oriented CI-Structures and Zero Support -/

section OrientedCIStructures

variable {α : Type*}

/-- An oriented CI-structure `σ : 𝒜_E → {-1, 0, 1}` vanishing outside `ciStatements ground`. -/
@[ext]
structure OrientedCIStructure (α : Type*) where
  /-- The ground set `E`. -/
  ground : Set α
  /-- Sign assignment `σ(ij|K) ∈ {-1, 0, 1}` on CI-statements. -/
  toFun : CIStatement α → SignType
  /-- `σ` vanishes outside `ciStatements ground`. -/
  zero_outside : ∀ s, s ∉ ciStatements ground → toFun s = 0

instance : CoeFun (OrientedCIStructure α) (fun _ ↦ CIStatement α → SignType) where
  coe := OrientedCIStructure.toFun

@[simp] lemma OrientedCIStructure.coe_mk (E : Set α) (f : CIStatement α → SignType)
    (hf : ∀ s, s ∉ ciStatements E → f s = 0) :
    ((⟨E, f, hf⟩ : OrientedCIStructure α) : CIStatement α → SignType) = f := by rfl

/-- Evaluation `σ(ij|K)` of `σ` at `(ij|K)`. -/
def OrientedCIStructure.eval (σ : OrientedCIStructure α) (i j : α) (K : Set α) : SignType :=
  σ.toFun (CIStatement.mkStmt i j K)

lemma OrientedCIStructure.eval_def (σ : OrientedCIStructure α) (i j : α) (K : Set α) :
    σ.eval i j K = σ.toFun (CIStatement.mkStmt i j K) := by rfl

lemma OrientedCIStructure.eval_comm (σ : OrientedCIStructure α) (i j : α) (K : Set α) :
    σ.eval i j K = σ.eval j i K := by
  simp only [OrientedCIStructure.eval_def, CIStatement.mkStmt_comm]

lemma OrientedCIStructure.eval_eq_zero_of_notMem {σ : OrientedCIStructure α} {i j : α} {K : Set α}
    (h : CIStatement.mkStmt i j K ∉ ciStatements σ.ground) : σ.eval i j K = 0 :=
  σ.zero_outside _ h

lemma OrientedCIStructure.ne_zero_mem_ciStatements {σ : OrientedCIStructure α} {i j : α}
    {K : Set α} (h : σ.eval i j K ≠ 0) : CIStatement.mkStmt i j K ∈ ciStatements σ.ground :=
  by_contra fun hnot ↦ h (σ.eval_eq_zero_of_notMem hnot)

/-- Extensionality via `ground` and `eval`. -/
theorem OrientedCIStructure.ext_eval {σ₁ σ₂ : OrientedCIStructure α}
    (hground : σ₁.ground = σ₂.ground) (heval : ∀ i j K, σ₁.eval i j K = σ₂.eval i j K) :
    σ₁ = σ₂ := by
  ext1
  · exact hground
  · ext s
    by_cases hs : s ∈ ciStatements σ₁.ground
    · obtain ⟨i, j, _, _, _, _, hpair⟩ := hs
      have hmk : s = CIStatement.mkStmt i j s.cond := by
        cases s; rw [CIStatement.mkStmt_def]; simp only [CIStatement.mk.injEq] at hpair ⊢
        exact ⟨hpair, trivial⟩
      rw [hmk]; exact heval i j s.cond
    · rw [σ₁.zero_outside s hs, σ₂.zero_outside s (hground ▸ hs)]

/-- The zero-support CI-structure `σ⁻¹(0) ∩ 𝒜_E` associated to `σ`. -/
def OrientedCIStructure.zeroSupportCIStructure (σ : OrientedCIStructure α) : CIStructure α where
  ground := σ.ground
  carrier := {s ∈ ciStatements σ.ground | σ.toFun s = 0}
  subset_ciStatements _ hs := hs.1

@[simp] lemma OrientedCIStructure.zeroSupportCIStructure_ground (σ : OrientedCIStructure α) :
    σ.zeroSupportCIStructure.ground = σ.ground := by rfl

@[simp] lemma OrientedCIStructure.zeroSupportCIStructure_indep_iff (σ : OrientedCIStructure α)
    (i j : α) (K : Set α) :
    σ.zeroSupportCIStructure.Indep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements σ.ground ∧ σ.eval i j K = 0 := by
  rw [CIStructure.indep_def]; rfl

lemma OrientedCIStructure.zeroSupportCIStructure_dep_iff (σ : OrientedCIStructure α)
    (i j : α) (K : Set α) :
    σ.zeroSupportCIStructure.Dep i j K ↔ σ.eval i j K ≠ 0 := by
  rw [CIStructure.dep_iff, OrientedCIStructure.zeroSupportCIStructure_ground,
    OrientedCIStructure.zeroSupportCIStructure_indep_iff]
  exact ⟨fun ⟨hs, hnot⟩ h0 ↦ hnot ⟨hs, h0⟩,
    fun hne ↦ ⟨σ.ne_zero_mem_ciStatements hne, fun ⟨_, h0⟩ ↦ hne h0⟩⟩

end OrientedCIStructures

/-! ### 2. Associated Oriented CI-Structure `σ_ℳ` and Lemma `\label{welldefomci}` -/

section AssociatedOrientedCI

variable {α : Type*}

private lemma sign_mul_ne_zero_ci {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  revert ha hb; cases a <;> cases b <;> decide
private lemma sign_eq_of_ne_neg_ci {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ -b) :
    a = b := by revert h ha hb; cases a <;> cases b <;> decide
private lemma sign_neg_eq_of_ne_ci {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) :
    -a = b := by revert h ha hb; cases a <;> cases b <;> decide
private lemma mem_supp_of_pos {X : SignedSet α} {x : α} (h : x ∈ X.posSupport) :
    x ∈ X.support := by rw [SignedSet.mem_support_iff, SignedSet.mem_posSupport_iff.mp h]; decide
private lemma mem_supp_of_neg {X : SignedSet α} {x : α} (h : x ∈ X.negSupport) :
    x ∈ X.support := by rw [SignedSet.mem_support_iff, SignedSet.mem_negSupport_iff.mp h]; decide

private lemma elim_sign_eq_or {X Y Z : SignedSet α} {e z : α}
    (hZp : Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e})
    (hZn : Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e}) (hz : z ∈ Z.support) :
    (z ∈ X.support ∧ Z z = X z) ∨ (z ∈ Y.support ∧ Z z = Y z) := by
  rcases SignedSet.support_eq_posSupport_union_negSupport Z ▸ hz with hp | hn
  · exact (hZp hp).1.imp
      (fun hx ↦ ⟨mem_supp_of_pos hx, (SignedSet.mem_posSupport_iff.mp hp).trans
        (SignedSet.mem_posSupport_iff.mp hx).symm⟩)
      (fun hy ↦ ⟨mem_supp_of_pos hy, (SignedSet.mem_posSupport_iff.mp hp).trans
        (SignedSet.mem_posSupport_iff.mp hy).symm⟩)
  · exact (hZn hn).1.imp
      (fun hx ↦ ⟨mem_supp_of_neg hx, (SignedSet.mem_negSupport_iff.mp hn).trans
        (SignedSet.mem_negSupport_iff.mp hx).symm⟩)
      (fun hy ↦ ⟨mem_supp_of_neg hy, (SignedSet.mem_negSupport_iff.mp hn).trans
        (SignedSet.mem_negSupport_iff.mp hy).symm⟩)

private lemma exists_circuit_eq_sign (ℳ : OrientedMatroid α) {X : SignedSet α}
    (hX : X ∈ ℳ.circuits) {x : α} (hx : x ∈ X.support) {s : SignType} (hs : s ≠ 0) :
    ∃ X' ∈ ℳ.circuits, X'.support = X.support ∧ X' x = s := by
  by_cases h : X x = s
  · exact ⟨X, hX, rfl, h⟩
  · refine ⟨-X, (isSignedCircuitFamily_def _ ▸ ℳ.isSignedCircuitFamily).2.1 X hX,
      SignedSet.support_neg X, ?_⟩
    rw [SignedSet.neg_apply]; exact sign_neg_eq_of_ne_ci (SignedSet.mem_support_iff.mp hx) hs h

/-- **Lemma `\label{welldefomci}`** (paper lines 236–241): if `(ij|K) ∉ [[ℳ.underlyingMatroid]]`,
then `X i * X j = Y i * Y j` for any `X, Y ∈ ℳ.circuits` with `{i, j} ⊆ X.support, Y.support ⊆ ijK`.
-/
theorem orientedMatroid_circuit_sign_mul_eq (ℳ : OrientedMatroid α) {i j : α} {K : Set α}
    (hdep : (matroidCI ℳ.underlyingMatroid).Dep i j K) {X Y : SignedSet α}
    (hX : X ∈ ℳ.circuits) (hijX : {i, j} ⊆ X.support) (hXK : X.support ⊆ insert i (insert j K))
    (hY : Y ∈ ℳ.circuits) (hijY : {i, j} ⊆ Y.support)
    (hYK : Y.support ⊆ insert i (insert j K)) : X i * X j = Y i * Y j := by
  by_contra hne
  obtain ⟨X', hX', hX's, hX'j⟩ :=
    exists_circuit_eq_sign ℳ hX (hijX (Or.inr rfl)) (by decide : (1 : SignType) ≠ 0)
  obtain ⟨Y', hY', hY's, hY'j⟩ :=
    exists_circuit_eq_sign ℳ hY (hijY (Or.inr rfl)) (by decide : (-1 : SignType) ≠ 0)
  have hmulX : X' i * X' j = X i * X j := by
    rcases (isSignedCircuitFamily_def _ ▸ ℳ.isSignedCircuitFamily).2.2.1 X' hX' X hX
        (hX's ▸ Subset.rfl) with rfl | rfl <;> simp
  have hmulY : Y' i * Y' j = Y i * Y j := by
    rcases (isSignedCircuitFamily_def _ ▸ ℳ.isSignedCircuitFamily).2.2.1 Y' hY' Y hY
        (hY's ▸ Subset.rfl) with rfl | rfl <;> simp
  have hi_eq : X' i = Y' i := by
    rw [← hmulX, ← hmulY, hX'j, hY'j, mul_one, mul_neg_one] at hne
    exact sign_eq_of_ne_neg_ci (SignedSet.mem_support_iff.mp (hX's ▸ hijX (Or.inl rfl)))
      (SignedSet.mem_support_iff.mp (hY's ▸ hijY (Or.inl rfl))) hne
  have hi_target : i ∈ (X'.posSupport \ Y'.negSupport) ∪ (X'.negSupport \ Y'.posSupport) := by
    rcases SignedSet.support_eq_posSupport_union_negSupport X' ▸ (hX's ▸ hijX (Or.inl rfl)) with
      hip | hin
    · exact Or.inl ⟨hip, fun hyn ↦ by
        have h1 := SignedSet.mem_posSupport_iff.mp hip
        rw [hi_eq, SignedSet.mem_negSupport_iff.mp hyn] at h1; cases h1⟩
    · exact Or.inr ⟨hin, fun hyp ↦ by
        have h1 := SignedSet.mem_negSupport_iff.mp hin
        rw [hi_eq, SignedSet.mem_posSupport_iff.mp hyp] at h1; cases h1⟩
  obtain ⟨Z, hZ, hZp, hZn, hiZ⟩ :=
    (satisfiesStrongElim_def _ ▸ ℳ.satisfiesStrongElim) X' hX' Y' hY' j
      ⟨SignedSet.mem_posSupport_iff.mpr hX'j, SignedSet.mem_negSupport_iff.mpr hY'j⟩ i hi_target
  have hZsub : Z.support ⊆ insert i (insert j K) := fun z hz ↦
    (elim_sign_eq_or hZp hZn hz).elim (fun h ↦ hXK (hX's ▸ h.1)) fun h ↦ hYK (hY's ▸ h.1)
  have hjZ : j ∉ Z.support := fun hj ↦
    (SignedSet.support_eq_posSupport_union_negSupport Z ▸ hj).elim
      (fun hp ↦ (hZp hp).2 rfl) (fun hn ↦ (hZn hn).2 rfl)
  obtain ⟨_, _, hpair_or_disj⟩ := (matroidCI_dep_iff_circuits ℳ.underlyingMatroid i j K).mp hdep
  rcases hpair_or_disj Z.support (ℳ.underlyingMatroid_isCircuit_iff.mpr ⟨Z, hZ, rfl⟩) hZsub with
    hsub | hdisj
  · exact hjZ (hsub (Or.inr rfl))
  · exact disjoint_left.mp hdisj hiZ (Or.inl rfl)

private def HasOrientedCIWitness (ℳ : OrientedMatroid α) (s : CIStatement α) : Prop :=
  ∃ (i j : α) (X : SignedSet α), s = CIStatement.mkStmt i j s.cond ∧
    (matroidCI ℳ.underlyingMatroid).Dep i j s.cond ∧
    X ∈ ℳ.circuits ∧ {i, j} ⊆ X.support ∧ X.support ⊆ insert i (insert j s.cond)

private noncomputable def orientedCIFun (ℳ : OrientedMatroid α) (s : CIStatement α) : SignType := by
  classical
  exact if h : HasOrientedCIWitness ℳ s then
    h.choose_spec.choose_spec.choose h.choose *
      h.choose_spec.choose_spec.choose h.choose_spec.choose
  else 0

/-- The oriented CI-structure `σ_ℳ` associated to an oriented matroid `ℳ` (lines 234–235). -/
noncomputable def orientedCI (ℳ : OrientedMatroid α) : OrientedCIStructure α where
  ground := ℳ.ground
  toFun := orientedCIFun ℳ
  zero_outside s hs := by
    classical unfold orientedCIFun
    split_ifs with h
    · rcases h with ⟨_, _, _, hmk, hdep, _⟩
      have hmem := hdep.1; rw [matroidCI_ground, OrientedMatroid.underlyingMatroid_E, ← hmk] at hmem
      exact (hs hmem).elim
    · rfl

@[simp] lemma orientedCI_ground (ℳ : OrientedMatroid α) :
    (orientedCI ℳ).ground = ℳ.ground := by rfl

/-- Characterization of `orientedCI ℳ` via a witnessing signed circuit `X ∈ ℳ.circuits`. -/
theorem orientedCI_eval_eq_sign_mul (ℳ : OrientedMatroid α) {i j : α} {K : Set α}
    (hdep : (matroidCI ℳ.underlyingMatroid).Dep i j K) {X : SignedSet α}
    (hX : X ∈ ℳ.circuits) (hijX : {i, j} ⊆ X.support) (hXK : X.support ⊆ insert i (insert j K)) :
    (orientedCI ℳ).eval i j K = X i * X j := by
  classical
  have hex : HasOrientedCIWitness ℳ (CIStatement.mkStmt i j K) :=
    ⟨i, j, X, rfl, hdep, hX, hijX, hXK⟩
  rw [OrientedCIStructure.eval_def]
  change orientedCIFun ℳ (CIStatement.mkStmt i j K) = X i * X j
  unfold orientedCIFun; simp only [hex, ↓reduceDIte]
  let a := hex.choose; let b := hex.choose_spec.choose; let Y0 := hex.choose_spec.choose_spec.choose
  obtain ⟨hmk, _, hY0, hijY0, hYK0⟩ := hex.choose_spec.choose_spec.choose_spec
  have hpair : s(i, j) = s(a, b) := by
    simpa [a, b, CIStatement.mkStmt_pair] using congrArg CIStatement.pair hmk
  change Y0 a * Y0 b = X i * X j
  rcases Sym2.eq_iff.mp hpair with ⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩
  · rw [hi_eq, hj_eq]
    exact orientedMatroid_circuit_sign_mul_eq ℳ (by rwa [← hi_eq, ← hj_eq]) hY0 hijY0 hYK0 hX
      (by rwa [← hi_eq, ← hj_eq]) (by rwa [← hi_eq, ← hj_eq])
  · rw [hi_eq, hj_eq, mul_comm (X b) (X a)]
    exact orientedMatroid_circuit_sign_mul_eq ℳ
      (by rw [← hi_eq, ← hj_eq]; exact (CIStructure.dep_comm _ _ _ _).mp hdep) hY0 hijY0 hYK0 hX
      (by rw [← hi_eq, ← hj_eq]; simpa [pair_comm] using hijX)
      (by rw [← hi_eq, ← hj_eq]; simpa [insert_comm] using hXK)

theorem orientedCI_eval_ne_zero_iff (ℳ : OrientedMatroid α) (i j : α) (K : Set α) :
    (orientedCI ℳ).eval i j K ≠ 0 ↔ (matroidCI ℳ.underlyingMatroid).Dep i j K := by
  classical
  refine ⟨fun hne ↦ ?_, fun hdep ↦ ?_⟩
  · by_contra hndep
    have hneg : ¬ HasOrientedCIWitness ℳ (CIStatement.mkStmt i j K) := by
      rintro ⟨a, b, _, hmk, hdep0, _⟩
      have hpair : s(i, j) = s(a, b) := by
        simpa [CIStatement.mkStmt_pair] using congrArg CIStatement.pair hmk
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hndep hdep0
      · exact hndep ((CIStructure.dep_comm _ _ _ _).mpr hdep0)
    rw [OrientedCIStructure.eval_def] at hne
    change orientedCIFun ℳ (CIStatement.mkStmt i j K) ≠ 0 at hne
    unfold orientedCIFun at hne; simp only [hneg, ↓reduceDIte] at hne; exact hne rfl
  · obtain ⟨_, ⟨C, hC, hijC, hCK⟩, _⟩ :=
      (matroidCI_dep_iff_circuits ℳ.underlyingMatroid i j K).mp hdep
    obtain ⟨X, hX, rfl⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hC
    rw [orientedCI_eval_eq_sign_mul ℳ hdep hX hijC hCK]
    exact sign_mul_ne_zero_ci (SignedSet.mem_support_iff.mp (hijC (Or.inl rfl)))
      (SignedSet.mem_support_iff.mp (hijC (Or.inr rfl)))

@[simp] theorem orientedCI_eval_eq_zero_iff (ℳ : OrientedMatroid α) (i j : α) (K : Set α) :
    (orientedCI ℳ).eval i j K = 0 ↔ ¬ (matroidCI ℳ.underlyingMatroid).Dep i j K :=
  not_ne_iff.symm.trans (not_congr (orientedCI_eval_ne_zero_iff ℳ i j K))

@[simp] theorem zeroSupportCIStructure_orientedCI (ℳ : OrientedMatroid α) :
    (orientedCI ℳ).zeroSupportCIStructure = matroidCI ℳ.underlyingMatroid := by
  refine CIStructure.ext_indep (by simp [OrientedMatroid.underlyingMatroid_E]) fun i j K ↦ ?_
  rw [OrientedCIStructure.zeroSupportCIStructure_indep_iff, orientedCI_ground,
    orientedCI_eval_eq_zero_iff, CIStructure.dep_iff, matroidCI_ground,
    OrientedMatroid.underlyingMatroid_E]
  exact ⟨fun ⟨hs, hndep⟩ ↦ by_contra fun hind ↦ hndep ⟨hs, hind⟩,
    fun hind ↦ ⟨by simpa [OrientedMatroid.underlyingMatroid_E] using hind.mem_ciStatements,
      fun hdep ↦ hdep.2 hind⟩⟩

end AssociatedOrientedCI

/-! ### 3. Axioms `(OCI1)–(OCI5)`, `(OCI6)`, and the Forward Theorem -/

section OCIAxioms

variable {α : Type*}

/-- Axiom `(OCI1)` (paper line 247): `σ(ij|K) ≠ 0 ⇒ σ(il|jKL) = 0`. -/
def OrientedCIStructure.SatisfiesOCI1 (σ : OrientedCIStructure α) : Prop :=
  ∀ ⦃i j l : α⦄ ⦃K L : Set α⦄, i ≠ j → i ≠ l → j ≠ l →
    i ∈ σ.ground → j ∈ σ.ground → l ∈ σ.ground → K ⊆ σ.ground → L ⊆ σ.ground → Disjoint K L →
    i ∉ K → j ∉ K → l ∉ K → i ∉ L → j ∉ L → l ∉ L →
    σ.eval i j K ≠ 0 → σ.eval i l (insert j (K ∪ L)) = 0

lemma OrientedCIStructure.satisfiesOCI1_def (σ : OrientedCIStructure α) :
    σ.SatisfiesOCI1 = (∀ ⦃i j l : α⦄ ⦃K L : Set α⦄, i ≠ j → i ≠ l → j ≠ l →
      i ∈ σ.ground → j ∈ σ.ground → l ∈ σ.ground → K ⊆ σ.ground → L ⊆ σ.ground → Disjoint K L →
      i ∉ K → j ∉ K → l ∉ K → i ∉ L → j ∉ L → l ∉ L →
      σ.eval i j K ≠ 0 → σ.eval i l (insert j (K ∪ L)) = 0) := by rfl

/-- Axiom `(OCI2)` (paper line 248): `σ(ij|K) = 0 ∧ σ(il|jK) = 0 ⇒ σ(ij|lK) = 0 ∧ σ(il|K) = 0`. -/
def OrientedCIStructure.SatisfiesOCI2 (σ : OrientedCIStructure α) : Prop :=
  ∀ ⦃i j l : α⦄ ⦃K : Set α⦄, i ≠ j → i ≠ l → j ≠ l →
    i ∈ σ.ground → j ∈ σ.ground → l ∈ σ.ground → K ⊆ σ.ground → i ∉ K → j ∉ K → l ∉ K →
    σ.eval i j K = 0 → σ.eval i l (insert j K) = 0 →
    σ.eval i j (insert l K) = 0 ∧ σ.eval i l K = 0

lemma OrientedCIStructure.satisfiesOCI2_def (σ : OrientedCIStructure α) :
    σ.SatisfiesOCI2 = (∀ ⦃i j l : α⦄ ⦃K : Set α⦄, i ≠ j → i ≠ l → j ≠ l →
      i ∈ σ.ground → j ∈ σ.ground → l ∈ σ.ground → K ⊆ σ.ground → i ∉ K → j ∉ K → l ∉ K →
      σ.eval i j K = 0 → σ.eval i l (insert j K) = 0 →
      σ.eval i j (insert l K) = 0 ∧ σ.eval i l K = 0) := by rfl

/-- Axiom `(OCI3)` (paper line 249): `σ(ij|K) ≠ 0 ⇒ σ(ij|L) ∈ {0, σ(ij|K)}` for nested `L, K`. -/
def OrientedCIStructure.SatisfiesOCI3 (σ : OrientedCIStructure α) : Prop :=
  ∀ ⦃i j : α⦄ ⦃K L : Set α⦄, CIStatement.mkStmt i j K ∈ ciStatements σ.ground →
    CIStatement.mkStmt i j L ∈ ciStatements σ.ground →
    σ.eval i j K ≠ 0 → (L ⊆ K ∨ K ⊆ L) → σ.eval i j L = 0 ∨ σ.eval i j L = σ.eval i j K

lemma OrientedCIStructure.satisfiesOCI3_def (σ : OrientedCIStructure α) :
    σ.SatisfiesOCI3 = (∀ ⦃i j : α⦄ ⦃K L : Set α⦄,
      CIStatement.mkStmt i j K ∈ ciStatements σ.ground →
      CIStatement.mkStmt i j L ∈ ciStatements σ.ground → σ.eval i j K ≠ 0 → (L ⊆ K ∨ K ⊆ L) →
      σ.eval i j L = 0 ∨ σ.eval i j L = σ.eval i j K) := by rfl

lemma OrientedCIStructure.SatisfiesOCI3.eval_eq_zero_or_eq {σ : OrientedCIStructure α}
    (h3 : σ.SatisfiesOCI3) {i j : α} {K L : Set α} (hK : σ.eval i j K ≠ 0)
    (hsub : L ⊆ K ∨ K ⊆ L) : σ.eval i j L = 0 ∨ σ.eval i j L = σ.eval i j K := by
  by_cases hL : CIStatement.mkStmt i j L ∈ ciStatements σ.ground
  · exact h3 (σ.ne_zero_mem_ciStatements hK) hL hK hsub
  · exact Or.inl (σ.eval_eq_zero_of_notMem hL)

/-- Axiom `(OCI4)` (paper line 250): `σ(il|K) * σ(ij|K) * σ(jl|K) ≤ 0`. -/
def OrientedCIStructure.SatisfiesOCI4 (σ : OrientedCIStructure α) : Prop :=
  ∀ ⦃i j l : α⦄ ⦃K : Set α⦄, i ≠ j → i ≠ l → j ≠ l →
    i ∈ σ.ground → j ∈ σ.ground → l ∈ σ.ground → K ⊆ σ.ground → i ∉ K → j ∉ K → l ∉ K →
    σ.eval i l K * σ.eval i j K * σ.eval j l K ≤ 0

lemma OrientedCIStructure.satisfiesOCI4_def (σ : OrientedCIStructure α) :
    σ.SatisfiesOCI4 = (∀ ⦃i j l : α⦄ ⦃K : Set α⦄, i ≠ j → i ≠ l → j ≠ l →
      i ∈ σ.ground → j ∈ σ.ground → l ∈ σ.ground → K ⊆ σ.ground → i ∉ K → j ∉ K → l ∉ K →
      σ.eval i l K * σ.eval i j K * σ.eval j l K ≤ 0) := by rfl

lemma OrientedCIStructure.SatisfiesOCI4.mul_nonpos {σ : OrientedCIStructure α}
    (h4 : σ.SatisfiesOCI4) (i j l : α) (K : Set α) :
    σ.eval i l K * σ.eval i j K * σ.eval j l K ≤ 0 := by
  by_cases h1 : CIStatement.mkStmt i l K ∈ ciStatements σ.ground; swap
  · simp [σ.eval_eq_zero_of_notMem h1]
  by_cases h2 : CIStatement.mkStmt i j K ∈ ciStatements σ.ground; swap
  · simp [σ.eval_eq_zero_of_notMem h2]
  by_cases h3 : CIStatement.mkStmt j l K ∈ ciStatements σ.ground; swap
  · simp [σ.eval_eq_zero_of_notMem h3]
  rw [mem_ciStatements_mkStmt_iff] at h1 h2 h3
  exact h4 h2.1 h1.1 h3.1 h1.2.1 h2.2.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
    h2.2.2.2.2.2 h1.2.2.2.2.2

/-- Axiom `(OCI5)` (paper line 251): `0 ≤ σ(il|jK) * σ(ij|lK) * σ(jl|iK)`. -/
def OrientedCIStructure.SatisfiesOCI5 (σ : OrientedCIStructure α) : Prop :=
  ∀ ⦃i j l : α⦄ ⦃K : Set α⦄, i ≠ j → i ≠ l → j ≠ l →
    i ∈ σ.ground → j ∈ σ.ground → l ∈ σ.ground → K ⊆ σ.ground → i ∉ K → j ∉ K → l ∉ K →
    0 ≤ σ.eval i l (insert j K) * σ.eval i j (insert l K) * σ.eval j l (insert i K)

lemma OrientedCIStructure.satisfiesOCI5_def (σ : OrientedCIStructure α) :
    σ.SatisfiesOCI5 = (∀ ⦃i j l : α⦄ ⦃K : Set α⦄, i ≠ j → i ≠ l → j ≠ l →
      i ∈ σ.ground → j ∈ σ.ground → l ∈ σ.ground → K ⊆ σ.ground → i ∉ K → j ∉ K → l ∉ K →
      0 ≤ σ.eval i l (insert j K) * σ.eval i j (insert l K) * σ.eval j l (insert i K)) := by rfl

lemma OrientedCIStructure.SatisfiesOCI5.mul_nonneg {σ : OrientedCIStructure α}
    (h5 : σ.SatisfiesOCI5) (i j l : α) (K : Set α) :
    0 ≤ σ.eval i l (insert j K) * σ.eval i j (insert l K) * σ.eval j l (insert i K) := by
  by_cases h1 : CIStatement.mkStmt i l (insert j K) ∈ ciStatements σ.ground; swap
  · simp [σ.eval_eq_zero_of_notMem h1]
  by_cases h2 : CIStatement.mkStmt i j (insert l K) ∈ ciStatements σ.ground; swap
  · simp [σ.eval_eq_zero_of_notMem h2]
  by_cases h3 : CIStatement.mkStmt j l (insert i K) ∈ ciStatements σ.ground; swap
  · simp [σ.eval_eq_zero_of_notMem h3]
  rw [mem_ciStatements_mkStmt_iff] at h1 h2 h3
  exact h5 h2.1 h1.1 h3.1 h1.2.1 h2.2.2.1 h1.2.2.1 (fun x hx ↦ h1.2.2.2.1 (Or.inr hx))
    (fun hx ↦ h1.2.2.2.2.1 (Or.inr hx)) (fun hx ↦ h2.2.2.2.2.2 (Or.inr hx))
    (fun hx ↦ h1.2.2.2.2.2 (Or.inr hx))

/-- The paper's five oriented CI axioms `(OCI1)–(OCI5)` (lines 247–251). -/
def OrientedCIStructure.IsOrientedMatroidCI (σ : OrientedCIStructure α) : Prop :=
  σ.SatisfiesOCI1 ∧ σ.SatisfiesOCI2 ∧ σ.SatisfiesOCI3 ∧ σ.SatisfiesOCI4 ∧ σ.SatisfiesOCI5

lemma OrientedCIStructure.isOrientedMatroidCI_def (σ : OrientedCIStructure α) :
    σ.IsOrientedMatroidCI = (σ.SatisfiesOCI1 ∧ σ.SatisfiesOCI2 ∧ σ.SatisfiesOCI3 ∧
      σ.SatisfiesOCI4 ∧ σ.SatisfiesOCI5) := by rfl

/-- The missing 4-element Grassmann–Plücker CI axiom `(OCI6)` repairing Theorem
`\label{circuitsignature}`: at least one cross-product is nonnegative. -/
def OrientedCIStructure.SatisfiesOCI6 (σ : OrientedCIStructure α) : Prop :=
  ∀ ⦃i j k l : α⦄ ⦃K : Set α⦄, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    i ∈ σ.ground → j ∈ σ.ground → k ∈ σ.ground → l ∈ σ.ground →
    K ⊆ σ.ground → i ∉ K → j ∉ K → k ∉ K → l ∉ K →
    0 ≤ σ.eval j k (insert i K) * σ.eval j k (insert l K) ∨
    0 ≤ σ.eval j l (insert i K) * σ.eval j l (insert k K) ∨
    0 ≤ σ.eval k l (insert i K) * σ.eval k l (insert j K)

lemma OrientedCIStructure.satisfiesOCI6_def (σ : OrientedCIStructure α) :
    σ.SatisfiesOCI6 = (∀ ⦃i j k l : α⦄ ⦃K : Set α⦄,
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      i ∈ σ.ground → j ∈ σ.ground → k ∈ σ.ground → l ∈ σ.ground →
      K ⊆ σ.ground → i ∉ K → j ∉ K → k ∉ K → l ∉ K →
      0 ≤ σ.eval j k (insert i K) * σ.eval j k (insert l K) ∨
      0 ≤ σ.eval j l (insert i K) * σ.eval j l (insert k K) ∨
      0 ≤ σ.eval k l (insert i K) * σ.eval k l (insert j K)) := by rfl

/-- Repaired oriented matroid CI-structure axioms `(OCI1)–(OCI6)`. -/
def OrientedCIStructure.IsFullOrientedMatroidCI (σ : OrientedCIStructure α) : Prop :=
  σ.IsOrientedMatroidCI ∧ σ.SatisfiesOCI6

lemma OrientedCIStructure.isFullOrientedMatroidCI_def (σ : OrientedCIStructure α) :
    σ.IsFullOrientedMatroidCI = (σ.IsOrientedMatroidCI ∧ σ.SatisfiesOCI6) := by rfl

lemma isSemiGraphoid_zeroSupportCIStructure_iff_oci2 (σ : OrientedCIStructure α) :
    σ.zeroSupportCIStructure.IsSemiGraphoid ↔ σ.SatisfiesOCI2 := by
  rw [CIStructure.isSemiGraphoid_def, OrientedCIStructure.satisfiesOCI2_def,
    OrientedCIStructure.zeroSupportCIStructure_ground]
  refine ⟨fun h i j l K hij hil hjl hiE hjE hlE hKE hiK hjK hlK h1 h2 ↦ ?_,
    fun h i j l K hij hil hjl hiE hjE hlE hKE hiK hjK hlK h1 h2 ↦ ?_⟩
  · have hsg := h hij hil hjl hiE hjE hlE hKE hiK hjK hlK
      ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, hKE, hiK, hjK⟩, h1⟩
      ⟨mem_ciStatements_mkStmt_iff.mpr
        ⟨hil, hiE, hlE, insert_subset hjE hKE, by simp [hij, hiK], by simp [hjl.symm, hlK]⟩, h2⟩
    exact ⟨hsg.2.2, hsg.1.2⟩
  · have hoci := h hij hil hjl hiE hjE hlE hKE hiK hjK hlK h1.2 h2.2
    exact ⟨⟨mem_ciStatements_mkStmt_iff.mpr ⟨hil, hiE, hlE, hKE, hiK, hlK⟩, hoci.2⟩,
      ⟨mem_ciStatements_mkStmt_iff.mpr
        ⟨hij, hiE, hjE, insert_subset hlE hKE, by simp [hil, hiK], by simp [hjl, hjK]⟩, hoci.1⟩⟩

lemma satisfiesMCI_zeroSupportCIStructure_iff_oci1 (σ : OrientedCIStructure α) :
    σ.zeroSupportCIStructure.SatisfiesMCI ↔ σ.SatisfiesOCI1 := by
  rw [CIStructure.satisfiesMCI_def, OrientedCIStructure.satisfiesOCI1_def,
    OrientedCIStructure.zeroSupportCIStructure_ground]
  refine ⟨fun h i j l K L hij hil hjl hiE hjE hlE hKE hLE hKL hiK hjK hlK hiL hjL hlL hne ↦ ?_,
    fun h i j l K L hij hil hjl hiE hjE hlE hKE hLE hKL hiK hjK hlK hiL hjL hlL hdep ↦ ?_⟩
  · exact (h hij hil hjl hiE hjE hlE hKE hLE hKL hiK hjK hlK hiL hjL hlL
      ((σ.zeroSupportCIStructure_dep_iff i j K).mpr hne)).2
  · exact ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hil, hiE, hlE, insert_subset hjE (union_subset hKE hLE),
        by simp [hij, hiK, hiL], by simp [hjl.symm, hlK, hlL]⟩,
      h hij hil hjl hiE hjE hlE hKE hLE hKL hiK hjK hlK hiL hjL hlL
        ((σ.zeroSupportCIStructure_dep_iff i j K).mp hdep)⟩

theorem isMatroidCI_zeroSupportCIStructure {σ : OrientedCIStructure α}
    (hOCI : σ.IsOrientedMatroidCI) : σ.zeroSupportCIStructure.IsMatroidCI :=
  ⟨(isSemiGraphoid_zeroSupportCIStructure_iff_oci2 σ).mpr hOCI.2.1,
    (satisfiesMCI_zeroSupportCIStructure_iff_oci1 σ).mpr hOCI.1⟩

private lemma orientedCI_satisfiesOCI4 (ℳ : OrientedMatroid α) :
    (orientedCI ℳ).SatisfiesOCI4 := by
  intro i j l K hij hil hjl _ _ _ _ _ hjK _
  by_cases hil0 : (orientedCI ℳ).eval i l K = 0; · simp [hil0]
  by_cases hij0 : (orientedCI ℳ).eval i j K = 0; · simp [hij0]
  by_cases hjl0 : (orientedCI ℳ).eval j l K = 0; · simp [hjl0]
  have hd_il := (orientedCI_eval_ne_zero_iff ℳ i l K).mp hil0
  have hd_ij := (orientedCI_eval_ne_zero_iff ℳ i j K).mp hij0
  have hd_jl := (orientedCI_eval_ne_zero_iff ℳ j l K).mp hjl0
  obtain ⟨_, ⟨Cx, hCx, hijCx, hCxK⟩, _⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid i j K).mp hd_ij
  obtain ⟨_, ⟨Cy, hCy, hilCy, hCyK⟩, _⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid i l K).mp hd_il
  obtain ⟨X₀, hX₀, rfl⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hCx
  obtain ⟨Y₀, hY₀, rfl⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hCy
  obtain ⟨X, hX, hXs, hXi⟩ :=
    exists_circuit_eq_sign ℳ hX₀ (hijCx (Or.inl rfl)) (by decide : (1 : SignType) ≠ 0)
  obtain ⟨Y, hY, hYs, hYi⟩ :=
    exists_circuit_eq_sign ℳ hY₀ (hilCy (Or.inl rfl)) (by decide : (-1 : SignType) ≠ 0)
  have hjY : j ∉ Y.support := fun h ↦ by
    rcases (hYs ▸ hCyK) h with rfl | rfl | hjK' <;> [exact hij rfl; exact hjl rfl; exact hjK hjK']
  have hlX : l ∉ X.support := fun h ↦ by
    rcases (hXs ▸ hCxK) h with rfl | rfl | hlK' <;> [exact hil rfl; exact hjl rfl; contradiction]
  have hj_target : j ∈ (X.posSupport \ Y.negSupport) ∪ (X.negSupport \ Y.posSupport) := by
    rcases SignedSet.support_eq_posSupport_union_negSupport X ▸ (hXs ▸ hijCx (Or.inr rfl)) with
      hp | hn
    · exact Or.inl ⟨hp, fun hyn ↦ hjY (mem_supp_of_neg hyn)⟩
    · exact Or.inr ⟨hn, fun hyp ↦ hjY (mem_supp_of_pos hyp)⟩
  obtain ⟨Z, hZ, hZp, hZn, hjZ⟩ :=
    (satisfiesStrongElim_def _ ▸ ℳ.satisfiesStrongElim) X hX Y hY i
      ⟨SignedSet.mem_posSupport_iff.mpr hXi, SignedSet.mem_negSupport_iff.mpr hYi⟩ j hj_target
  have hZsub : Z.support ⊆ insert j (insert l K) := fun z hz ↦ by
    have hzi : z ≠ i := fun h ↦ (SignedSet.support_eq_posSupport_union_negSupport Z ▸ hz).elim
      (fun hp ↦ (hZp hp).2 h) (fun hn ↦ (hZn hn).2 h)
    rcases elim_sign_eq_or hZp hZn hz with ⟨hx, _⟩ | ⟨hy, _⟩
    · have := (hXs ▸ hCxK) hx; simp only [mem_insert_iff] at this ⊢; tauto
    · have := (hYs ▸ hCyK) hy; simp only [mem_insert_iff] at this ⊢; tauto
  obtain ⟨_, _, hpair_or_disj⟩ := (matroidCI_dep_iff_circuits ℳ.underlyingMatroid j l K).mp hd_jl
  have hjlZ : {j, l} ⊆ Z.support :=
    (hpair_or_disj Z.support (ℳ.underlyingMatroid_isCircuit_iff.mpr ⟨Z, hZ, rfl⟩)
      hZsub).resolve_right fun hdisj ↦ disjoint_left.mp hdisj hjZ (Or.inl rfl)
  have hZj_eq : Z j = X j := ((elim_sign_eq_or hZp hZn hjZ).resolve_right (hjY ·.1)).2
  have hZl_eq : Z l = Y l :=
    ((elim_sign_eq_or hZp hZn (hjlZ (Or.inr rfl))).resolve_left (hlX ·.1)).2
  rw [orientedCI_eval_eq_sign_mul ℳ hd_il hY (hYs ▸ hilCy) (hYs ▸ hCyK),
    orientedCI_eval_eq_sign_mul ℳ hd_ij hX (hXs ▸ hijCx) (hXs ▸ hCxK),
    orientedCI_eval_eq_sign_mul ℳ hd_jl hZ hjlZ hZsub, hXi, hYi, hZj_eq, hZl_eq]
  have hXj_ne : X j ≠ 0 := SignedSet.mem_support_iff.mp (hXs ▸ hijCx (Or.inr rfl))
  have hYl_ne : Y l ≠ 0 := SignedSet.mem_support_iff.mp (hYs ▸ hilCy (Or.inr rfl))
  revert hXj_ne hYl_ne; generalize X j = a; generalize Y l = b; cases a <;> cases b <;> decide

private lemma orientedCI_satisfiesOCI5 (ℳ : OrientedMatroid α) :
    (orientedCI ℳ).SatisfiesOCI5 := by
  intro i j l K _ _ _ _ _ _ _ _ _ _
  by_cases h1 : (orientedCI ℳ).eval i l (insert j K) = 0; · simp [h1]
  by_cases h2 : (orientedCI ℳ).eval i j (insert l K) = 0; · simp [h2]
  by_cases h3 : (orientedCI ℳ).eval j l (insert i K) = 0; · simp [h3]
  have hd1 := (orientedCI_eval_ne_zero_iff ℳ i l (insert j K)).mp h1
  have hd2 := (orientedCI_eval_ne_zero_iff ℳ i j (insert l K)).mp h2
  have hd3 := (orientedCI_eval_ne_zero_iff ℳ j l (insert i K)).mp h3
  obtain ⟨_, ⟨C, hC, hijC, hCK⟩, _⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid i j (insert l K)).mp hd2
  obtain ⟨X, hX, rfl⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hC
  have hsub1 : X.support ⊆ insert i (insert l (insert j K)) := fun x hx ↦ by
    have := hCK hx; simp only [mem_insert_iff] at this ⊢; tauto
  have hsub3 : X.support ⊆ insert j (insert l (insert i K)) := fun x hx ↦ by
    have := hCK hx; simp only [mem_insert_iff] at this ⊢; tauto
  obtain ⟨_, _, hpair1⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid i l (insert j K)).mp hd1
  have hilX : {i, l} ⊆ X.support := (hpair1 X.support hC hsub1).resolve_right fun hdisj ↦
    disjoint_left.mp hdisj (hijC (Or.inl rfl)) (Or.inl rfl)
  rw [orientedCI_eval_eq_sign_mul ℳ hd1 hX hilX hsub1,
    orientedCI_eval_eq_sign_mul ℳ hd2 hX hijC hCK,
    orientedCI_eval_eq_sign_mul ℳ hd3 hX (pair_subset (hijC (Or.inr rfl)) (hilX (Or.inr rfl)))
      hsub3]
  have hXi : X i ≠ 0 := SignedSet.mem_support_iff.mp (hijC (Or.inl rfl))
  have hXj : X j ≠ 0 := SignedSet.mem_support_iff.mp (hijC (Or.inr rfl))
  have hXl : X l ≠ 0 := SignedSet.mem_support_iff.mp (hilX (Or.inr rfl))
  revert hXi hXj hXl; generalize X i = a; generalize X j = b; generalize X l = c
  cases a <;> cases b <;> cases c <;> decide

/-- Forward direction of Theorem `\label{circuitsignature}` (lines 262–274):
`orientedCI ℳ` satisfies `(OCI1)–(OCI5)`. -/
theorem isOrientedMatroidCI_orientedCI (ℳ : OrientedMatroid α) :
    (orientedCI ℳ).IsOrientedMatroidCI := by
  have hM : (orientedCI ℳ).zeroSupportCIStructure.IsMatroidCI := by
    rw [zeroSupportCIStructure_orientedCI]; exact matroidCI_isMatroidCI ℳ.underlyingMatroid
  refine ⟨(satisfiesMCI_zeroSupportCIStructure_iff_oci1 _).mp hM.2,
    (isSemiGraphoid_zeroSupportCIStructure_iff_oci2 _).mp hM.1, ?_,
    orientedCI_satisfiesOCI4 ℳ, orientedCI_satisfiesOCI5 ℳ⟩
  intro i j K L _ _ hne hsub
  by_cases hL0 : (orientedCI ℳ).eval i j L = 0; · exact Or.inl hL0
  right
  have hdK := (orientedCI_eval_ne_zero_iff ℳ i j K).mp hne
  have hdL := (orientedCI_eval_ne_zero_iff ℳ i j L).mp hL0
  obtain ⟨_, ⟨CK, hCK, hijCK, hCKsub⟩, _⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid i j K).mp hdK
  obtain ⟨_, ⟨CL, hCL, hijCL, hCLsub⟩, _⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid i j L).mp hdL
  obtain ⟨XK, hXK, rfl⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hCK
  obtain ⟨XL, hXL, rfl⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hCL
  rw [orientedCI_eval_eq_sign_mul ℳ hdL hXL hijCL hCLsub,
    orientedCI_eval_eq_sign_mul ℳ hdK hXK hijCK hCKsub]
  rcases hsub with hLK | hKL
  · exact orientedMatroid_circuit_sign_mul_eq ℳ hdK hXL hijCL
      (hCLsub.trans (insert_subset_insert (insert_subset_insert hLK))) hXK hijCK hCKsub
  · exact (orientedMatroid_circuit_sign_mul_eq ℳ hdL hXK hijCK
      (hCKsub.trans (insert_subset_insert (insert_subset_insert hKL))) hXL hijCL hCLsub).symm

private lemma four_dep_rk_eq (M : Matroid α) [RankFinite M] {i j k l : α} {K : Set α}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (_ : k ≠ l)
    (hiE : i ∈ M.E) (hjE : j ∈ M.E) (hkE : k ∈ M.E) (hlE : l ∈ M.E)
    (hKE : K ⊆ M.E) (hiK : i ∉ K) (hjK : j ∉ K) (hkK : k ∉ K) (hlK : l ∉ K)
    (hd_jki : (matroidCI M).Dep j k (insert i K)) (hd_jkl : (matroidCI M).Dep j k (insert l K))
    (hd_jli : (matroidCI M).Dep j l (insert i K)) (hd_jlk : (matroidCI M).Dep j l (insert k K))
    (hd_kli : (matroidCI M).Dep k l (insert i K)) (hd_klj : (matroidCI M).Dep k l (insert j K)) :
    (matroidCI M).Dep i k (insert j K) ∧ (matroidCI M).Dep i j (insert k K) ∧
    (matroidCI M).Dep i l (insert j K) ∧ (matroidCI M).Dep i j (insert l K) ∧
    M.rk (insert j (insert k K)) = M.rk (insert k K) + 1 ∧
    M.rk (insert j (insert l K)) = M.rk (insert l K) + 1 := by
  have h1 := (matroidCI_dep_iff_rk M j k (insert i K)).mp hd_jki
  have h2 := (matroidCI_dep_iff_rk M j k (insert l K)).mp hd_jkl
  have h3 := (matroidCI_dep_iff_rk M j l (insert i K)).mp hd_jli
  have h4 := (matroidCI_dep_iff_rk M j l (insert k K)).mp hd_jlk
  have h5 := (matroidCI_dep_iff_rk M k l (insert i K)).mp hd_kli
  have h6 := (matroidCI_dep_iff_rk M k l (insert j K)).mp hd_klj
  rw [insert_comm j i K, insert_comm k i K, insert_comm j i (insert k K)] at h1
  rw [insert_comm j i K, insert_comm l i K, insert_comm j i (insert l K)] at h3
  rw [insert_comm l k K] at h4
  rw [insert_comm k i K, insert_comm l i K, insert_comm k i (insert l K)] at h5
  rw [insert_comm k j K, insert_comm l j K, insert_comm k j (insert l K)] at h6
  have hsm := M.rk_submod (insert i (insert j (insert k K))) (insert i (insert j (insert l K)))
  have hu : insert i (insert j (insert k K)) ∪ insert i (insert j (insert l K)) =
      insert i (insert j (insert k (insert l K))) := by
    ext x; simp only [mem_union, mem_insert_iff]; tauto
  have hm_inter : M.rk (insert i (insert j K)) ≤
      M.rk (insert i (insert j (insert k K)) ∩ insert i (insert j (insert l K))) :=
    M.rk_mono (subset_inter (insert_subset_insert (insert_subset_insert (subset_insert k K)))
      (insert_subset_insert (insert_subset_insert (subset_insert l K))))
  have hm_jkl := M.rk_mono (subset_insert i (insert j (insert k (insert l K))))
  have hle_j := rk_insert_le (M.isRkFinite_set (insert j K)) i
  rw [hu] at hsm
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega⟩ <;> rw [matroidCI_dep_iff_rk]
  · refine ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hik, hiE, hkE, insert_subset hjE hKE,
      by simp [hij, hiK], by simp [hjk.symm, hkK]⟩, by rw [insert_comm k j K]; omega⟩
  · exact ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, insert_subset hkE hKE,
      by simp [hik, hiK], by simp [hjk, hjK]⟩, by omega⟩
  · refine ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hil, hiE, hlE, insert_subset hjE hKE,
      by simp [hij, hiK], by simp [hjl.symm, hlK]⟩, by rw [insert_comm l j K]; omega⟩
  · exact ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE, insert_subset hlE hKE,
      by simp [hil, hiK], by simp [hjl, hjK]⟩, by omega⟩

private lemma oci6_branch_contra (ℳ : OrientedMatroid α) {i a b c : α} {K : Set α}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) (hiE : i ∈ ℳ.ground) (haE : a ∈ ℳ.ground)
    (hbE : b ∈ ℳ.ground) (hKE : K ⊆ ℳ.ground) (hiK : i ∉ K) (haK : a ∉ K) (hbK : b ∉ K)
    {Z X : SignedSet α} (hZ : Z ∈ ℳ.circuits) (hX : X ∈ ℳ.circuits) (habZ : {a, b} ⊆ Z.support)
    (hZsub : Z.support ⊆ insert a (insert b (insert c K))) (hiX : i ∈ X.support)
    (habX : {a, b} ⊆ X.support) (hXsub : X.support ⊆ insert i (insert a (insert b K)))
    (hZa : Z a = X a) (hZb : Z b = X b)
    (hd_ab_c : (matroidCI ℳ.underlyingMatroid).Dep a b (insert c K))
    (hd_ia_b : (matroidCI ℳ.underlyingMatroid).Dep i a (insert b K))
    (hd_ib_a : (matroidCI ℳ.underlyingMatroid).Dep i b (insert a K))
    (hd_ab_i : (matroidCI ℳ.underlyingMatroid).Dep a b (insert i K))
    (hneg : (orientedCI ℳ).eval a b (insert i K) * (orientedCI ℳ).eval a b (insert c K) < 0) :
    False := by
  have hXsub_iba : X.support ⊆ insert i (insert b (insert a K)) := fun x hx ↦ by
    have := hXsub hx; simp only [mem_insert_iff] at this ⊢; tauto
  have hXi_sq : X i * X i = 1 := by
    have hne : X i ≠ 0 := SignedSet.mem_support_iff.mp hiX
    revert hne; generalize X i = s; cases s <;> decide
  have h1 : (orientedCI ℳ).eval a b (insert c K) =
      (orientedCI ℳ).eval i a (insert b K) * (orientedCI ℳ).eval i b (insert a K) := by
    rw [orientedCI_eval_eq_sign_mul ℳ hd_ab_c hZ habZ hZsub,
      orientedCI_eval_eq_sign_mul ℳ hd_ia_b hX (pair_subset hiX (habX (Or.inl rfl))) hXsub,
      orientedCI_eval_eq_sign_mul ℳ hd_ib_a hX (pair_subset hiX (habX (Or.inr rfl))) hXsub_iba,
      hZa, hZb]
    calc X a * X b = (X i * X i) * (X a * X b) := by rw [hXi_sq, one_mul]
      _ = (X i * X a) * (X i * X b) := by ac_rfl
  have h5 := orientedCI_satisfiesOCI5 ℳ hia hib hab hiE haE hbE hKE hiK haK hbK
  have h_ib := (orientedCI_eval_ne_zero_iff ℳ i b (insert a K)).mpr hd_ib_a
  have h_ia := (orientedCI_eval_ne_zero_iff ℳ i a (insert b K)).mpr hd_ia_b
  have h_ab := (orientedCI_eval_ne_zero_iff ℳ a b (insert i K)).mpr hd_ab_i
  rw [h1] at hneg
  revert h5 hneg h_ib h_ia h_ab
  generalize (orientedCI ℳ).eval i b (insert a K) = sa
  generalize (orientedCI ℳ).eval i a (insert b K) = sb
  generalize (orientedCI ℳ).eval a b (insert i K) = sc
  cases sa <;> cases sb <;> cases sc <;> decide

/-- Every `orientedCI ℳ` also satisfies `(OCI6)`. -/
theorem isFullOrientedMatroidCI_orientedCI (ℳ : OrientedMatroid α) :
    (orientedCI ℳ).IsFullOrientedMatroidCI := by
  refine ⟨isOrientedMatroidCI_orientedCI ℳ, fun i j k l K hij hik hil hjk hjl hkl hiE hjE hkE hlE
      hKE hiK hjK hkK hlK ↦ ?_⟩
  rw [orientedCI_ground, ← OrientedMatroid.underlyingMatroid_E ℳ] at hiE hjE hkE hlE hKE
  by_contra! hneg; rcases hneg with ⟨hp1, hp2, hp3⟩
  have hd_jki := (orientedCI_eval_ne_zero_iff ℳ j k (insert i K)).mp fun h ↦ by simp [h] at hp1
  have hd_jkl := (orientedCI_eval_ne_zero_iff ℳ j k (insert l K)).mp fun h ↦ by simp [h] at hp1
  have hd_jli := (orientedCI_eval_ne_zero_iff ℳ j l (insert i K)).mp fun h ↦ by simp [h] at hp2
  have hd_jlk := (orientedCI_eval_ne_zero_iff ℳ j l (insert k K)).mp fun h ↦ by simp [h] at hp2
  have hd_kli := (orientedCI_eval_ne_zero_iff ℳ k l (insert i K)).mp fun h ↦ by simp [h] at hp3
  have hd_klj := (orientedCI_eval_ne_zero_iff ℳ k l (insert j K)).mp fun h ↦ by simp [h] at hp3
  obtain ⟨hd_ikj, hd_ijk, hd_ilj, hd_ijl, hrk_jk, hrk_jl⟩ := four_dep_rk_eq ℳ.underlyingMatroid
    hij hik hil hjk hjl hkl hiE hjE hkE hlE hKE hiK hjK hkK hlK
    hd_jki hd_jkl hd_jli hd_jlk hd_kli hd_klj
  rw [OrientedMatroid.underlyingMatroid_E ℳ] at hiE hjE hkE hlE hKE
  obtain ⟨_, ⟨Cl, hCl, hjkCl, hClsub⟩, _⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid j k (insert i K)).mp hd_jki
  obtain ⟨_, ⟨Ck, hCk, hjlCk, hCksub⟩, _⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid j l (insert i K)).mp hd_jli
  obtain ⟨Xl0, hXl0, rfl⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hCl
  obtain ⟨Xk0, hXk0, rfl⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hCk
  have hi_mem_of_rk : ∀ {b : α} {C : Set α}, ℳ.underlyingMatroid.IsCircuit C → {j, b} ⊆ C →
      C ⊆ insert j (insert b (insert i K)) →
      ℳ.underlyingMatroid.rk (insert j (insert b K)) =
        ℳ.underlyingMatroid.rk (insert b K) + 1 → i ∈ C := fun {b C} hC hjbC hCsub hrk ↦ by
    by_contra hni
    have hsub : C \ {j} ⊆ insert b K := fun x ⟨hxC, hxj⟩ ↦ (hCsub hxC).elim (fun h ↦ (hxj h).elim)
      fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (fun h'' ↦ (hni (h'' ▸ hxC)).elim) Or.inr
    have hr2 := (mem_closure_iff_rk_insert_eq (ℳ.underlyingMatroid.isRkFinite_set _)
      (OrientedMatroid.underlyingMatroid_E ℳ ▸ hjE)).mp (ℳ.underlyingMatroid.closure_mono hsub
        (hC.mem_closure_sdiff_singleton_of_mem (hjbC (Or.inl rfl))))
    omega
  obtain ⟨Xl, hXl, hXls, hXli⟩ := exists_circuit_eq_sign ℳ hXl0
    (hi_mem_of_rk hCl hjkCl hClsub hrk_jk) (by decide : (1 : SignType) ≠ 0)
  obtain ⟨Xk, hXk, hXks, hXki⟩ := exists_circuit_eq_sign ℳ hXk0
    (hi_mem_of_rk hCk hjlCk hCksub hrk_jl) (by decide : (-1 : SignType) ≠ 0)
  have hl_not_Xl : l ∉ Xl.support := fun h ↦ by
    rcases (hXls ▸ hClsub) h with rfl | rfl | rfl | hlK' <;> contradiction
  have hk_not_Xk : k ∉ Xk.support := fun h ↦ by
    rcases (hXks ▸ hCksub) h with rfl | rfl | rfl | hkK' <;> contradiction
  have hk_target : k ∈ (Xl.posSupport \ Xk.negSupport) ∪ (Xl.negSupport \ Xk.posSupport) := by
    rcases SignedSet.support_eq_posSupport_union_negSupport Xl ▸ (hXls ▸ hjkCl (Or.inr rfl)) with
      hp | hn
    · exact Or.inl ⟨hp, fun hyn ↦ hk_not_Xk (mem_supp_of_neg hyn)⟩
    · exact Or.inr ⟨hn, fun hyp ↦ hk_not_Xk (mem_supp_of_pos hyp)⟩
  obtain ⟨Z, hZ, hZp, hZn, hkZ⟩ :=
    (satisfiesStrongElim_def _ ▸ ℳ.satisfiesStrongElim) Xl hXl Xk hXk i
      ⟨SignedSet.mem_posSupport_iff.mpr hXli, SignedSet.mem_negSupport_iff.mpr hXki⟩ k hk_target
  have hZsub : Z.support ⊆ insert j (insert k (insert l K)) := fun z hz ↦ by
    have hzi : z ≠ i := fun h ↦ (SignedSet.support_eq_posSupport_union_negSupport Z ▸ hz).elim
      (fun hp ↦ (hZp hp).2 h) (fun hn ↦ (hZn hn).2 h)
    rcases elim_sign_eq_or hZp hZn hz with ⟨hl, _⟩ | ⟨hk, _⟩
    · have := (hXls ▸ hClsub) hl; simp only [mem_insert_iff] at this ⊢; tauto
    · have := (hXks ▸ hCksub) hk; simp only [mem_insert_iff] at this ⊢; tauto
  have hZC : ℳ.underlyingMatroid.IsCircuit Z.support :=
    ℳ.underlyingMatroid_isCircuit_iff.mpr ⟨Z, hZ, rfl⟩
  have hZsub' : Z.support ⊆ insert k (insert l (insert j K)) := fun x hx ↦ by
    have := hZsub hx; simp only [mem_insert_iff] at this ⊢; tauto
  obtain ⟨_, _, hpair_jk⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid j k (insert l K)).mp hd_jkl
  have hjkZ : {j, k} ⊆ Z.support := (hpair_jk Z.support hZC hZsub).resolve_right fun hdisj ↦
    disjoint_left.mp hdisj hkZ (Or.inr rfl)
  obtain ⟨_, _, hpair_kl⟩ :=
    (matroidCI_dep_iff_circuits ℳ.underlyingMatroid k l (insert j K)).mp hd_klj
  have hklZ : {k, l} ⊆ Z.support := (hpair_kl Z.support hZC hZsub').resolve_right fun hdisj ↦
    disjoint_left.mp hdisj hkZ (Or.inl rfl)
  have hZk_eq : Z k = Xl k :=
    ((elim_sign_eq_or hZp hZn hkZ).resolve_right fun h ↦ hk_not_Xk h.1).2
  have hZl_eq : Z l = Xk l :=
    ((elim_sign_eq_or hZp hZn (hklZ (Or.inr rfl))).resolve_left fun h ↦ hl_not_Xl h.1).2
  rcases (elim_sign_eq_or hZp hZn (hjkZ (Or.inl rfl))).imp And.right And.right with hZj | hZj
  · refine oci6_branch_contra ℳ hij hik hjk hiE hjE hkE hKE hiK hjK hkK hZ hXl hjkZ hZsub
      (hXls ▸ hi_mem_of_rk hCl hjkCl hClsub hrk_jk)
      (pair_subset (hXls ▸ hjkCl (Or.inl rfl)) (hXls ▸ hjkCl (Or.inr rfl)))
      ?_ hZj hZk_eq hd_jkl hd_ijk hd_ikj hd_jki hp1
    intro x hx; have := (hXls ▸ hClsub) hx; simp only [mem_insert_iff] at this ⊢; tauto
  · refine oci6_branch_contra ℳ hij hil hjl hiE hjE hlE hKE hiK hjK hlK hZ hXk
      (pair_subset (hjkZ (Or.inl rfl)) (hklZ (Or.inr rfl))) ?_
      (hXks ▸ hi_mem_of_rk hCk hjlCk hCksub hrk_jl)
      (pair_subset (hXks ▸ hjlCk (Or.inl rfl)) (hXks ▸ hjlCk (Or.inr rfl)))
      ?_ hZj hZl_eq hd_jlk hd_ijl hd_ilj hd_jli hp2
    · intro x hx; have := hZsub hx; simp only [mem_insert_iff] at this ⊢; tauto
    · intro x hx; have := (hXks ▸ hCksub) hx; simp only [mem_insert_iff] at this ⊢; tauto

end OCIAxioms

/-! ### 4. Circuit Signature `\eqref{circuitsignature}`, Reconstruction, and Errata -/

section Reconstruction

variable {α : Type*}

private lemma dep_of_isCircuit {M : Matroid α} [RankFinite M] {C : Set α} (hC : M.IsCircuit C)
    {a b : α} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) : (matroidCI M).Dep a b (C \ {a, b}) := by
  refine (matroidCI_dep_iff_circuits M a b (C \ {a, b})).mpr ⟨mem_ciStatements_mkStmt_iff.mpr
    ⟨hab, hC.subset_ground ha, hC.subset_ground hb, sdiff_subset.trans hC.subset_ground,
      fun h ↦ h.2 (Or.inl rfl), fun h ↦ h.2 (Or.inr rfl)⟩,
    ⟨C, hC, pair_subset ha hb, fun x hx ↦ by
      by_cases hxa : x = a; · exact Or.inl hxa
      by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
      exact Or.inr (Or.inr ⟨hx, fun h ↦ h.elim hxa hxb⟩)⟩, fun C' hC' hC'sub ↦ ?_⟩
  exact Or.inl ((hC'.eq_of_subset_isCircuit hC
    (hC'sub.trans (insert_subset ha (insert_subset hb sdiff_subset)))).symm ▸ pair_subset ha hb)

private lemma sdiff_singleton_sdiff_pair_eq (U : Set α) (a b c e f g : α)
    (h : ∀ w, w = a ∨ w = b ∨ w = c ↔ w = e ∨ w = f ∨ w = g) :
    (U \ {a}) \ {b, c} = U \ {e, f, g} := by
  ext x; have hx := h x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto

private lemma insert_sdiff_three_eq (C : Set α) (a b c : α) {p q r : α}
    (hp : p ∈ C) (hpq : p ≠ q) (hpr : p ≠ r)
    (h : ∀ w, w = p ∨ w = q ∨ w = r ↔ w = a ∨ w = b ∨ w = c) :
    insert p (C \ {a, b, c}) = C \ {q, r} := by
  ext y; have hy := h y; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  by_cases hyp : y = p <;> simp_all

private lemma insert_sdiff_four_eq (U : Set α) (a b c d : α) {p q r s : α}
    (hp : p ∈ U) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (h : ∀ w, w = p ∨ w = q ∨ w = r ∨ w = s ↔ w = a ∨ w = b ∨ w = c ∨ w = d) :
    (U \ {q}) \ {r, s} = insert p (U \ {a, b, c, d}) := by
  ext x; have hx := h x; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  by_cases hxp : x = p
  · simp_all
  · simp_all; tauto

private lemma dep_of_nullity_eq_one_of_isCircuit {M : Matroid α} [M.Finite] {T C₀ : Set α}
    (hTE : T ⊆ M.E) (hnull : M.nullity T = 1) (hC₀ : M.IsCircuit C₀) (hC₀T : C₀ ⊆ T)
    {a b : α} (ha : a ∈ C₀) (hb : b ∈ C₀) (hab : a ≠ b) :
    (matroidCI M).Dep a b (T \ {a, b}) := by
  have hTeq : insert a (insert b (T \ {a, b})) = T := by
    ext x; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all [hC₀T ha, hC₀T hb]
  refine (matroidCI_dep_iff_circuits M a b (T \ {a, b})).mpr ⟨mem_ciStatements_mkStmt_iff.mpr
    ⟨hab, hTE (hC₀T ha), hTE (hC₀T hb), sdiff_subset.trans hTE,
      fun h ↦ h.2 (Or.inl rfl), fun h ↦ h.2 (Or.inr rfl)⟩,
    ⟨C₀, hC₀, pair_subset ha hb, hTeq.symm ▸ hC₀T⟩, fun C' hC' hC'sub ↦ ?_⟩
  rw [hTeq] at hC'sub
  suffices hEq : C' = C₀ from Or.inl (hEq ▸ pair_subset ha hb)
  by_contra hne
  have hss : C' ∩ C₀ ⊂ C' := ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦
    hne (hC'.eq_of_subset_isCircuit hC₀ (h ▸ inter_subset_right))⟩
  obtain ⟨x', hx'⟩ := hC'.nonempty; obtain ⟨x₀, hx₀⟩ := hC₀.nonempty
  have hTfin := M.ground_finite.subset hTE
  have hr1 : M.rk C' + 1 = C'.ncard := by
    rw [(hC'.sdiff_singleton_isBasis hx').rk_eq_ncard,
      ncard_sdiff_singleton_add_one hx' (hTfin.subset hC'sub)]
  have hr0 : M.rk C₀ + 1 = C₀.ncard := by
    rw [(hC₀.sdiff_singleton_isBasis hx₀).rk_eq_ncard,
      ncard_sdiff_singleton_add_one hx₀ (hTfin.subset hC₀T)]
  have hr_int : M.rk (C' ∩ C₀) = (C' ∩ C₀).ncard := (hC'.ssubset_indep hss).rk_eq_ncard
  have hsm1 := M.rk_submod C' C₀
  have hcard1 := ncard_union_add_ncard_inter C' C₀ (hTfin.subset hC'sub) (hTfin.subset hC₀T)
  have hsm2 := M.rk_submod (C' ∪ C₀) (T \ (C' ∪ C₀))
  rw [union_sdiff_cancel (union_subset hC'sub hC₀T), inter_sdiff_self, rk_empty, zero_add] at hsm2
  have hr_diff : M.rk (T \ (C' ∪ C₀)) ≤ (T \ (C' ∪ C₀)).ncard := rk_le_ncard hTfin.sdiff
  have hcard2 : (C' ∪ C₀).ncard + (T \ (C' ∪ C₀)).ncard = T.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right ((hTfin.subset hC'sub).union (hTfin.subset hC₀T))
      hTfin.sdiff, union_sdiff_cancel (union_subset hC'sub hC₀T)]
  have hsum := M.rk_add_nullity (X := T) (M.ground_finite.subset inter_subset_right)
  rw [inter_eq_self_of_subset_left hTE] at hsum; omega

private lemma dep_pair_sdiff_of_modular {M : Matroid α} [M.Finite] {C₁ C₂ : Set α}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hmod : IsModularCircuitPair M C₁ C₂)
    {a b : α} (ha₁ : a ∈ C₁) (ha₂ : a ∉ C₂) (hb₁ : b ∈ C₁) (hb₂ : b ∉ C₂) (hab : a ≠ b)
    (hrk_ua : M.rk ((C₁ ∪ C₂) \ {a}) = M.rk (C₁ ∪ C₂))
    (hrk_ub : M.rk ((C₁ ∪ C₂) \ {b}) = M.rk (C₁ ∪ C₂)) :
    (matroidCI M).Dep a b ((C₁ ∪ C₂) \ {a, b}) := by
  have hUE : C₁ ∪ C₂ ⊆ M.E := union_subset hC₁.subset_ground hC₂.subset_ground
  have hC₁fin := M.set_finite C₁ hC₁.subset_ground
  have hKeq : (C₁ ∪ C₂) \ {a, b} = (C₁ \ {a, b}) ∪ C₂ := by
    ext x; simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all
  have hKint : (C₁ \ {a, b}) ∩ C₂ = C₁ ∩ C₂ := by
    ext x; simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all
  have hsm := M.rk_submod (C₁ \ {a, b}) C₂; rw [← hKeq, hKint] at hsm
  have hIa := hC₁.sdiff_singleton_isBasis ha₁
  have hIab : M.Indep (C₁ \ {a, b}) := hIa.indep.subset fun x ⟨hx1, hx⟩ ↦ ⟨hx1, mt Or.inl hx⟩
  have hcard_ab : (C₁ \ {a, b}).ncard + 1 = (C₁ \ {a}).ncard := by
    rw [show C₁ \ {a, b} = (C₁ \ {a}) \ {b} from by ext; simp [mem_sdiff]; tauto]
    exact ncard_sdiff_singleton_add_one ⟨hb₁, hab.symm⟩ hC₁fin.sdiff
  have hrk_ab : M.rk (C₁ \ {a, b}) + 1 = M.rk C₁ := by
    rw [hIab.rk_eq_ncard, hcard_ab, ← hIa.rk_eq_ncard]
  have h1_le_rk : 1 ≤ M.rk C₁ := by
    rw [hIa.rk_eq_ncard]; exact (ncard_pos hC₁fin.sdiff).mpr ⟨b, hb₁, hab.symm⟩
  have hiaK : insert a ((C₁ ∪ C₂) \ {a, b}) = (C₁ ∪ C₂) \ {b} := by
    ext x; simp only [mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]
    by_cases hxa : x = a <;> simp_all
  have hibK : insert b ((C₁ ∪ C₂) \ {a, b}) = (C₁ ∪ C₂) \ {a} := by
    ext x; simp only [mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]
    by_cases hxb : x = b
    · simp_all [hab.symm]
    · simp_all
  have hijK : insert a (insert b ((C₁ ∪ C₂) \ {a, b})) = C₁ ∪ C₂ := by
    rw [hibK]; exact insert_sdiff_singleton.trans (insert_eq_of_mem (Or.inl ha₁))
  have hle_b := rk_insert_le (M.isRkFinite_set ((C₁ ∪ C₂) \ {a, b})) b; rw [hibK, hrk_ua] at hle_b
  have hmod' : M.rk C₁ + M.rk C₂ = M.rk (C₁ ∪ C₂) + M.rk (C₁ ∩ C₂) :=
    isModularCircuitPair_def _ _ _ ▸ hmod
  rw [matroidCI_dep_iff_rk]
  refine ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hab, hC₁.subset_ground ha₁, hC₁.subset_ground hb₁,
    sdiff_subset.trans hUE, fun h ↦ h.2 (Or.inl rfl), fun h ↦ h.2 (Or.inr rfl)⟩, ?_⟩
  rw [hijK, hiaK, hibK, hrk_ua, hrk_ub]; omega

section
attribute [local instance] Classical.propDecidable

/-- The circuit signature formula `\eqref{circuitsignature}` (paper line 258). -/
noncomputable def circuitSignatureOfCI (σ : OrientedCIStructure α) (C : Set α) (c₀ : α) :
    SignedSet α :=
  ⟨fun c ↦ if c ∈ C then if c = c₀ then 1 else σ.eval c c₀ (C \ {c, c₀}) else 0⟩

lemma circuitSignatureOfCI_def (σ : OrientedCIStructure α) (C : Set α) (c₀ : α) :
    circuitSignatureOfCI σ C c₀ =
      ⟨fun c ↦ if c ∈ C then if c = c₀ then 1 else σ.eval c c₀ (C \ {c, c₀}) else 0⟩ := by rfl

end

lemma circuitSignatureOfCI_apply_self (σ : OrientedCIStructure α) {C : Set α} {c₀ : α}
    (hc₀ : c₀ ∈ C) : circuitSignatureOfCI σ C c₀ c₀ = 1 := by
  classical simp [circuitSignatureOfCI, hc₀]

lemma circuitSignatureOfCI_apply_ne (σ : OrientedCIStructure α) {C : Set α} {c c₀ : α}
    (hc : c ∈ C) (hne : c ≠ c₀) :
    circuitSignatureOfCI σ C c₀ c = σ.eval c c₀ (C \ {c, c₀}) := by
  classical simp [circuitSignatureOfCI, hc, hne]

lemma circuitSignatureOfCI_apply_notMem (σ : OrientedCIStructure α) {C : Set α} {c c₀ : α}
    (hc : c ∉ C) : circuitSignatureOfCI σ C c₀ c = 0 := by
  classical simp [circuitSignatureOfCI, hc]

lemma circuitSignatureOfCI_support {σ : OrientedCIStructure α} (hFin : σ.ground.Finite)
    (hOCI : σ.IsOrientedMatroidCI) {C : Set α}
    (hC : (matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
      (isMatroidCI_zeroSupportCIStructure hOCI)).IsCircuit C)
    {c₀ : α} (hc₀ : c₀ ∈ C) : (circuitSignatureOfCI σ C c₀).support = C := by
  ext c; rw [SignedSet.mem_support_iff]
  by_cases hc : c ∈ C
  · simp only [hc, iff_true]
    by_cases heq : c = c₀
    · subst heq; rw [circuitSignatureOfCI_apply_self σ hc₀]; decide
    · rw [circuitSignatureOfCI_apply_ne σ hc heq, ← σ.zeroSupportCIStructure_dep_iff,
        ← matroidCI_matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
          (isMatroidCI_zeroSupportCIStructure hOCI)]
      exact dep_of_isCircuit hC hc hc₀ heq
  · simp [circuitSignatureOfCI_apply_notMem σ hc, hc]

/-- Basepoint independence of `\eqref{circuitsignature}` via `(OCI5)` (paper line 276). -/
theorem circuitSignatureOfCI_eq_smul {σ : OrientedCIStructure α} (hFin : σ.ground.Finite)
    (hOCI : σ.IsOrientedMatroidCI) {C : Set α}
    (hC : (matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
      (isMatroidCI_zeroSupportCIStructure hOCI)).IsCircuit C)
    {c₀ c₁ : α} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) (x : α) :
    circuitSignatureOfCI σ C c₁ x =
      circuitSignatureOfCI σ C c₀ c₁ * circuitSignatureOfCI σ C c₀ x := by
  by_cases hx : x ∈ C; swap; · simp [circuitSignatureOfCI_apply_notMem σ hx]
  by_cases h10 : c₁ = c₀
  · subst h10; rw [circuitSignatureOfCI_apply_self σ hc₀, one_mul]
  have hne10 : σ.eval c₁ c₀ (C \ {c₁, c₀}) ≠ 0 := by
    rw [← circuitSignatureOfCI_apply_ne σ hc₁ h10, ← SignedSet.mem_support_iff,
      circuitSignatureOfCI_support hFin hOCI hC hc₀]; exact hc₁
  by_cases hx1 : x = c₁
  · rw [hx1, circuitSignatureOfCI_apply_self σ hc₁, circuitSignatureOfCI_apply_ne σ hc₁ h10]
    revert hne10; generalize σ.eval c₁ c₀ (C \ {c₁, c₀}) = s; cases s <;> decide
  by_cases hx0 : x = c₀
  · rw [hx0, circuitSignatureOfCI_apply_ne σ hc₀ (Ne.symm h10),
      circuitSignatureOfCI_apply_ne σ hc₁ h10, circuitSignatureOfCI_apply_self σ hc₀,
      mul_one, σ.eval_comm]
    exact congrArg (σ.eval c₁ c₀) (congrArg (C \ ·) (pair_comm c₀ c₁))
  rw [circuitSignatureOfCI_apply_ne σ hx hx1, circuitSignatureOfCI_apply_ne σ hc₁ h10,
    circuitSignatureOfCI_apply_ne σ hx hx0]
  have e1 := insert_sdiff_three_eq C x c₁ c₀ hc₁ (Ne.symm hx1) h10 (fun w ↦ by tauto)
  have e2 := insert_sdiff_three_eq C x c₁ c₀ hc₀ (Ne.symm hx0) (Ne.symm h10) (fun w ↦ by tauto)
  have e3 := insert_sdiff_three_eq C x c₁ c₀ hx hx1 hx0 (fun w ↦ by tauto)
  have h5 := hOCI.2.2.2.2.mul_nonneg x c₁ c₀ (C \ {x, c₁, c₀}); rw [e1, e2, e3] at h5
  have hne_xc0 : σ.eval x c₀ (C \ {x, c₀}) ≠ 0 := by
    rw [← circuitSignatureOfCI_apply_ne σ hx hx0, ← SignedSet.mem_support_iff,
      circuitSignatureOfCI_support hFin hOCI hC hc₀]; exact hx
  have hne_xc1 : σ.eval x c₁ (C \ {x, c₁}) ≠ 0 := by
    rw [← circuitSignatureOfCI_apply_ne σ hx hx1, ← SignedSet.mem_support_iff,
      circuitSignatureOfCI_support hFin hOCI hC hc₁]; exact hx
  revert h5 hne_xc0 hne_xc1 hne10
  generalize σ.eval x c₀ (C \ {x, c₀}) = a; generalize σ.eval x c₁ (C \ {x, c₁}) = b
  generalize σ.eval c₁ c₀ (C \ {c₁, c₀}) = c; cases a <;> cases b <;> cases c <;> decide

/-- The circuit signature family `\eqref{circuitsignature}` determined by `σ`. -/
noncomputable def circuitsOfCI (σ : OrientedCIStructure α) (hFin : σ.ground.Finite)
    (hOCI : σ.IsOrientedMatroidCI) : Set (SignedSet α) :=
  {X | ∃ C, (matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
      (isMatroidCI_zeroSupportCIStructure hOCI)).IsCircuit C ∧
    ∃ c₀ ∈ C, X = circuitSignatureOfCI σ C c₀ ∨ X = -circuitSignatureOfCI σ C c₀}

theorem isCircuitSignature_circuitsOfCI (σ : OrientedCIStructure α) (hFin : σ.ground.Finite)
    (hOCI : σ.IsOrientedMatroidCI) :
    IsCircuitSignature (matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
      (isMatroidCI_zeroSupportCIStructure hOCI)) (circuitsOfCI σ hFin hOCI) := by
  refine isCircuitSignature_def _ _ ▸ ⟨fun X ⟨C, hC, c₀, hc₀, hEq⟩ ↦ ⟨?_, C, hC, c₀, hc₀, ?_⟩,
    fun C hC ↦ let ⟨c₀, hc₀⟩ := hC.nonempty; ⟨circuitSignatureOfCI σ C c₀,
      ⟨C, hC, c₀, hc₀, Or.inl rfl⟩, circuitSignatureOfCI_support hFin hOCI hC hc₀⟩, ?_⟩
  · rcases hEq with rfl | rfl
    · rwa [circuitSignatureOfCI_support hFin hOCI hC hc₀]
    · rwa [SignedSet.support_neg, circuitSignatureOfCI_support hFin hOCI hC hc₀]
  · exact hEq.elim (fun h ↦ Or.inr (congrArg Neg.neg h)) fun h ↦ Or.inl (by simp [h])
  · rintro X ⟨C₁, hC₁, c₁, hc₁, hX⟩ Y ⟨C₂, hC₂, c₂, hc₂, hY⟩ hsupp
    have hCeq : C₁ = C₂ := by
      have h1 : X.support = C₁ := hX.elim
        (fun h ↦ h ▸ circuitSignatureOfCI_support hFin hOCI hC₁ hc₁)
        fun h ↦ h ▸ (SignedSet.support_neg _).trans (circuitSignatureOfCI_support hFin hOCI hC₁ hc₁)
      have h2 : Y.support = C₂ := hY.elim
        (fun h ↦ h ▸ circuitSignatureOfCI_support hFin hOCI hC₂ hc₂)
        fun h ↦ h ▸ (SignedSet.support_neg _).trans (circuitSignatureOfCI_support hFin hOCI hC₂ hc₂)
      exact h1.symm.trans (hsupp.trans h2)
    subst hCeq
    have hne : circuitSignatureOfCI σ C₁ c₁ c₂ ≠ 0 := by
      rw [← SignedSet.mem_support_iff, circuitSignatureOfCI_support hFin hOCI hC₁ hc₁]; exact hc₂
    have hsm := circuitSignatureOfCI_eq_smul hFin hOCI hC₁ hc₁ hc₂
    have hs_or : circuitSignatureOfCI σ C₁ c₁ c₂ = 1 ∨
        circuitSignatureOfCI σ C₁ c₁ c₂ = -1 := by
      revert hne; generalize circuitSignatureOfCI σ C₁ c₁ c₂ = s0; cases s0 <;> decide
    rcases hs_or with hs | hs
    · have hpos : circuitSignatureOfCI σ C₁ c₂ = circuitSignatureOfCI σ C₁ c₁ :=
        SignedSet.ext (funext fun x ↦ by simpa [hs] using hsm x)
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp [hpos]
    · have hneg : circuitSignatureOfCI σ C₁ c₂ = -circuitSignatureOfCI σ C₁ c₁ :=
        SignedSet.ext (funext fun x ↦ by simpa [hs] using hsm x)
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp [hneg]

private lemma circuitsOfCI_sign_mul {σ : OrientedCIStructure α} (hFin : σ.ground.Finite)
    (hOCI : σ.IsOrientedMatroidCI) {X : SignedSet α} (hX : X ∈ circuitsOfCI σ hFin hOCI)
    {a b : α} (ha : a ∈ X.support) (hb : b ∈ X.support) (hab : a ≠ b) :
    X a * X b = σ.eval a b (X.support \ {a, b}) := by
  have hSig := isCircuitSignature_def _ _ ▸ isCircuitSignature_circuitsOfCI σ hFin hOCI
  have hXC := (hSig.1 X hX).1
  rcases hSig.2.2 X hX (circuitSignatureOfCI σ X.support b)
      ⟨X.support, hXC, b, hb, Or.inl rfl⟩
      (circuitSignatureOfCI_support hFin hOCI hXC hb).symm with hEq | hNeg
  · rw [hEq, circuitSignatureOfCI_apply_ne σ ha hab, circuitSignatureOfCI_apply_self σ hb, mul_one,
      circuitSignatureOfCI_support hFin hOCI hXC hb]
  · rw [hNeg, SignedSet.neg_apply, SignedSet.neg_apply, neg_mul_neg,
      circuitSignatureOfCI_apply_ne σ ha hab, circuitSignatureOfCI_apply_self σ hb, mul_one,
      SignedSet.support_neg, circuitSignatureOfCI_support hFin hOCI hXC hb]

private lemma eval_sdiff_eq_sign_mul {σ : OrientedCIStructure α} (hFin : σ.ground.Finite)
    (hOCI : σ.IsOrientedMatroidCI) {W : SignedSet α} (hW : W ∈ circuitsOfCI σ hFin hOCI)
    {a b : α} (ha : a ∈ W.support) (hb : b ∈ W.support) (hab : a ≠ b) {K : Set α}
    (hWsub : W.support \ {a, b} ⊆ K)
    (hdep : (matroidCI (matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
      (isMatroidCI_zeroSupportCIStructure hOCI))).Dep a b K) :
    σ.eval a b K = W a * W b := by
  have hne : σ.eval a b K ≠ 0 := by
    rw [← σ.zeroSupportCIStructure_dep_iff,
      ← matroidCI_matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
        (isMatroidCI_zeroSupportCIStructure hOCI)]; exact hdep
  have hWne : σ.eval a b (W.support \ {a, b}) ≠ 0 := by
    rw [← circuitsOfCI_sign_mul hFin hOCI hW ha hb hab]
    exact sign_mul_ne_zero_ci (SignedSet.mem_support_iff.mp ha) (SignedSet.mem_support_iff.mp hb)
  rcases hOCI.2.2.1.eval_eq_zero_or_eq hne (Or.inl hWsub) with h0 | hEq
  · exact (hWne h0).elim
  · exact hEq.symm.trans (circuitsOfCI_sign_mul hFin hOCI hW ha hb hab).symm

/-- Modular-pair elimination for `circuitsOfCI` under `(OCI1)–(OCI6)` (lines 278–320). -/
theorem satisfiesModularElim_circuitsOfCI (σ : OrientedCIStructure α) (hFin : σ.ground.Finite)
    (hFull : σ.IsFullOrientedMatroidCI) :
    SatisfiesModularElim (matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
      (isMatroidCI_zeroSupportCIStructure (σ.isFullOrientedMatroidCI_def ▸ hFull).1))
      (circuitsOfCI σ hFin (σ.isFullOrientedMatroidCI_def ▸ hFull).1) := by
  have hOCI : σ.IsOrientedMatroidCI := (σ.isFullOrientedMatroidCI_def ▸ hFull).1
  have hOCI6 : σ.SatisfiesOCI6 := (σ.isFullOrientedMatroidCI_def ▸ hFull).2
  let M := matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
    (isMatroidCI_zeroSupportCIStructure hOCI)
  have hSig := isCircuitSignature_def _ _ ▸ isCircuitSignature_circuitsOfCI σ hFin hOCI
  refine satisfiesModularElim_def _ _ ▸ fun X hX Y hY hne hmod e he ↦ ?_
  have hXC := (hSig.1 X hX).1; have hYC := (hSig.1 Y hY).1
  have hne_supp : X.support ≠ Y.support := fun hEq ↦ (hSig.2.2 X hX Y hY hEq).elim
    (fun h ↦ (SignedSet.disjoint_posSupport_negSupport X).le_bot ⟨he.1, h ▸ he.2⟩) hne
  have heX : e ∈ X.support := mem_supp_of_pos he.1
  have heY : e ∈ Y.support := mem_supp_of_neg he.2
  obtain ⟨⟨C, ⟨hC, hCUe⟩, _⟩, hprops⟩ :=
    existsUnique_circuit_of_modularCircuitPair hXC hYC hne_supp hmod ⟨heX, heY⟩
  have hCsub := hprops C hC hCUe
  obtain ⟨f, hfX, hfY⟩ := not_subset.mp fun hsub ↦ hne_supp (hXC.eq_of_subset_isCircuit hYC hsub)
  obtain ⟨g, hgY, hgX⟩ := not_subset.mp fun hsub ↦
    hne_supp (hYC.eq_of_subset_isCircuit hXC hsub).symm
  have hfC : f ∈ C := hCsub.1 ⟨hfX, hfY⟩; have hgC : g ∈ C := hCsub.2.1 ⟨hgY, hgX⟩
  obtain ⟨Z₀, hZ₀, hZ₀s⟩ := hSig.2.1 C hC
  obtain ⟨Z, hZ, hZs, hZf⟩ : ∃ Z ∈ circuitsOfCI σ hFin hOCI, Z.support = C ∧ Z f = X f := by
    by_cases h : Z₀ f = X f
    · exact ⟨Z₀, hZ₀, hZ₀s, h⟩
    · refine ⟨-Z₀, (hSig.1 Z₀ hZ₀).2, (SignedSet.support_neg Z₀).trans hZ₀s, ?_⟩
      rw [SignedSet.neg_apply]
      exact sign_neg_eq_of_ne_ci (SignedSet.mem_support_iff.mp (hZ₀s.symm ▸ hfC))
        (SignedSet.mem_support_iff.mp hfX) h
  let U := X.support ∪ Y.support
  have hUE : U ⊆ M.E := union_subset hXC.subset_ground hYC.subset_ground
  have hUfin : U.Finite := M.set_finite U hUE
  have hrk_sdiff : ∀ d ∈ U, M.rk (U \ {d}) = M.rk U := fun d hdU ↦ by
    have hd_cl : d ∈ M.closure (U \ {d}) := hdU.elim
      (fun hx ↦ M.closure_mono (sdiff_subset_sdiff_left subset_union_left)
        (hXC.mem_closure_sdiff_singleton_of_mem hx))
      (fun hy ↦ M.closure_mono (sdiff_subset_sdiff_left subset_union_right)
        (hYC.mem_closure_sdiff_singleton_of_mem hy))
    rw [← rk_closure_eq M (U \ {d}), ← closure_insert_eq_of_mem_closure hd_cl,
      insert_sdiff_singleton, insert_eq_of_mem hdU, rk_closure_eq]
  have hnull_sdiff : ∀ d ∈ U, M.nullity (U \ {d}) = 1 := fun d hdU ↦ by
    have hnullU : M.nullity U = 2 :=
      (isModularCircuitPair_iff_nullity_eq_two hXC hYC hne_supp).mp hmod
    have hrk := hrk_sdiff d hdU
    have hcard : (U \ {d}).ncard + 1 = U.ncard := ncard_sdiff_singleton_add_one hdU hUfin
    have hsum1 := M.rk_add_nullity (X := U) (hUfin.subset inter_subset_left)
    have hsum2 := M.rk_add_nullity (X := U \ {d}) (hUfin.sdiff.subset inter_subset_left)
    rw [inter_eq_self_of_subset_left hUE] at hsum1
    rw [inter_eq_self_of_subset_left (sdiff_subset.trans hUE)] at hsum2; omega
  have h_eval : ∀ {W : SignedSet α} {d a b : α}, W ∈ circuitsOfCI σ hFin hOCI →
      d ∈ U → W.support ⊆ U \ {d} → a ∈ W.support → b ∈ W.support → a ≠ b →
      σ.eval a b ((U \ {d}) \ {a, b}) = W a * W b := fun {W d a b} hW hdU hWd ha hb hab ↦
    eval_sdiff_eq_sign_mul hFin hOCI hW ha hb hab (sdiff_subset_sdiff_left hWd)
      (dep_of_nullity_eq_one_of_isCircuit (sdiff_subset.trans hUE) (hnull_sdiff d hdU)
        (hSig.1 W hW).1 hWd ha hb hab)
  have hef : e ≠ f := fun h ↦ hfY (h ▸ heY)
  have heg : e ≠ g := fun h ↦ hgX (h ▸ heX)
  have hfg : f ≠ g := fun h ↦ hgX (h ▸ hfX)
  have he_not_C : e ∉ C := fun heC ↦ (hCUe heC).2 rfl
  have hZg : Z g = Y g := by
    have ev_fg := (sdiff_singleton_sdiff_pair_eq U e f g e f g (fun w ↦ by tauto)) ▸
      h_eval hZ (Or.inl heX) (hZs.symm ▸ hCUe) (hZs.symm ▸ hfC) (hZs.symm ▸ hgC) hfg
    have ev_ef := (sdiff_singleton_sdiff_pair_eq U g e f e f g (fun w ↦ by tauto)) ▸
      h_eval hX (Or.inr hgY) (fun x hx ↦ ⟨Or.inl hx, fun h ↦ hgX (h ▸ hx)⟩) heX hfX hef
    have ev_eg := (sdiff_singleton_sdiff_pair_eq U f e g e f g (fun w ↦ by tauto)) ▸
      h_eval hY (Or.inl hfX) (fun x hx ↦ ⟨Or.inr hx, fun h ↦ hfY (h ▸ hx)⟩) heY hgY heg
    have h4 := hOCI.2.2.2.1.mul_nonpos e f g (U \ {e, f, g})
    rw [ev_eg, ev_ef, ev_fg, SignedSet.mem_posSupport_iff.mp he.1,
      SignedSet.mem_negSupport_iff.mp he.2, hZf] at h4
    have h1 := SignedSet.mem_support_iff.mp hfX
    have h2 := SignedSet.mem_support_iff.mp (hZs.symm ▸ hgC)
    have h3 := SignedSet.mem_support_iff.mp hgY
    revert h4 h1 h2 h3; generalize X f = a; generalize Z g = b; generalize Y g = c
    cases a <;> cases b <;> cases c <;> decide
  have h_mul_eq : ∀ {W : SignedSet α} {z b : α}, W ∈ circuitsOfCI σ hFin hOCI →
      z ∈ C → b ∈ C → z ∈ W.support → b ∈ W.support → Z b = W b →
      (matroidCI M).Dep z b (U \ {z, b}) → Z.support \ {z, b} ⊆ U \ {z, b} →
      W.support \ {z, b} ⊆ U \ {z, b} → Z z = W z := by
    intro W z b hW hzC hbC hzW hbW hZb hd_zb hZsub hWsub
    by_cases hzb : z = b; · exact hzb ▸ hZb
    have hEq := (eval_sdiff_eq_sign_mul hFin hOCI hZ (hZs.symm ▸ hzC) (hZs.symm ▸ hbC) hzb
      hZsub hd_zb).symm.trans (eval_sdiff_eq_sign_mul hFin hOCI hW hzW hbW hzb hWsub hd_zb)
    rw [hZb] at hEq
    have h1 := SignedSet.mem_support_iff.mp (hZs.symm ▸ hzC)
    have h2 := SignedSet.mem_support_iff.mp hzW
    have h3 := SignedSet.mem_support_iff.mp hbW
    revert hEq h1 h2 h3; generalize Z z = a; generalize W z = c; generalize W b = d
    cases a <;> cases c <;> cases d <;> decide
  have hZ_mem : ∀ z ∈ C, Z z = X z ∨ Z z = Y z := fun z hzC ↦ by
    have hzU : z ∈ U := (hCUe hzC).1
    have hze : z ≠ e := fun h ↦ he_not_C (h ▸ hzC)
    by_cases hzY : z ∈ Y.support; swap
    · left; have hzX : z ∈ X.support := hzU.resolve_right hzY
      by_cases hzf : z = f; · exact hzf ▸ hZf
      exact h_mul_eq hX hzC hfC hzX hfX hZf (dep_pair_sdiff_of_modular hXC hYC hmod hzX hzY hfX hfY
        hzf (hrk_sdiff z hzU) (hrk_sdiff f (Or.inl hfX)))
        (sdiff_subset_sdiff_left (hZs ▸ hCUe.trans sdiff_subset))
        (sdiff_subset_sdiff_left subset_union_left)
    by_cases hzX : z ∈ X.support; swap
    · right; by_cases hzg : z = g; · exact hzg ▸ hZg
      have hmod' : IsModularCircuitPair M Y.support X.support := by
        rw [isModularCircuitPair_def, add_comm (M.rk Y.support), union_comm, inter_comm]
        exact isModularCircuitPair_def _ _ _ ▸ hmod
      exact h_mul_eq hY hzC hgC hzY hgY hZg
        (show (matroidCI M).Dep z g (U \ {z, g}) from by
          change (matroidCI M).Dep z g ((X.support ∪ Y.support) \ {z, g})
          rw [union_comm X.support Y.support]
          exact dep_pair_sdiff_of_modular hYC hXC hmod' hzY hzX hgY hgX hzg
            (by rw [← union_comm X.support Y.support]; exact hrk_sdiff z hzU)
            (by rw [← union_comm X.support Y.support]; exact hrk_sdiff g (Or.inr hgY)))
        (sdiff_subset_sdiff_left (hZs ▸ hCUe.trans sdiff_subset))
        (sdiff_subset_sdiff_left subset_union_right)
    by_contra! hne_both
    have hXz_neg : X z = -Z z := (sign_neg_eq_of_ne_ci
      (SignedSet.mem_support_iff.mp (hZs.symm ▸ hzC))
      (SignedSet.mem_support_iff.mp hzX) hne_both.1).symm
    have hYz_neg : Y z = -Z z := (sign_neg_eq_of_ne_ci
      (SignedSet.mem_support_iff.mp (hZs.symm ▸ hzC))
      (SignedSet.mem_support_iff.mp hzY) hne_both.2).symm
    have hzf : z ≠ f := fun h ↦ hfY (h ▸ hzY)
    have hzg : z ≠ g := fun h ↦ hgX (h ▸ hzX)
    let K₁ := U \ {e, f, g, z}
    have ev_fz_e := (insert_sdiff_four_eq U e f g z (Or.inl heX) heg hef (Ne.symm hze)
      (fun w ↦ by tauto)) ▸ h_eval hX (Or.inr hgY)
        (fun x hx ↦ ⟨Or.inl hx, fun h ↦ hgX (h ▸ hx)⟩) hfX hzX (Ne.symm hzf)
    have ev_fz_g := (insert_sdiff_four_eq U e f g z (Or.inr hgY) (Ne.symm heg) (Ne.symm hfg)
      (Ne.symm hzg) (fun w ↦ by tauto)) ▸ h_eval hZ (Or.inl heX)
        (hZs.symm ▸ hCUe) (hZs.symm ▸ hfC) (hZs.symm ▸ hzC) (Ne.symm hzf)
    have ev_gz_e := (insert_sdiff_four_eq U e f g z (Or.inl heX) hef heg (Ne.symm hze)
      (fun w ↦ by tauto)) ▸ h_eval hY (Or.inl hfX)
        (fun x hx ↦ ⟨Or.inr hx, fun h ↦ hfY (h ▸ hx)⟩) hgY hzY (Ne.symm hzg)
    have ev_gz_f := (insert_sdiff_four_eq U e f g z (Or.inl hfX) (Ne.symm hef) hfg (Ne.symm hzf)
      (fun w ↦ by tauto)) ▸ h_eval hZ (Or.inl heX)
        (hZs.symm ▸ hCUe) (hZs.symm ▸ hgC) (hZs.symm ▸ hzC) (Ne.symm hzg)
    have ev_fg_z := (insert_sdiff_four_eq U e f g z (Or.inl hzX) hze hzf hzg
      (fun w ↦ by tauto)) ▸ h_eval hZ (Or.inl heX)
        (hZs.symm ▸ hCUe) (hZs.symm ▸ hfC) (hZs.symm ▸ hgC) hfg
    obtain ⟨⟨C', ⟨hC', hC'Uz⟩, _⟩, hprops'⟩ :=
      existsUnique_circuit_of_modularCircuitPair hXC hYC hne_supp hmod ⟨hzX, hzY⟩
    have hd_fg_e := (insert_sdiff_four_eq U e f g z (Or.inl heX) (Ne.symm hze) hef heg
      (fun w ↦ by tauto)) ▸ dep_of_nullity_eq_one_of_isCircuit (sdiff_subset.trans hUE)
        (hnull_sdiff z hzU) hC' hC'Uz ((hprops' C' hC' hC'Uz).1 ⟨hfX, hfY⟩)
        ((hprops' C' hC' hC'Uz).2.1 ⟨hgY, hgX⟩) hfg
    have hfg_e_ne : σ.eval f g (insert e K₁) ≠ 0 := by
      rw [← σ.zeroSupportCIStructure_dep_iff, ← matroidCI_matroidOfCI
        (σ.zeroSupportCIStructure_ground.symm ▸ hFin) (isMatroidCI_zeroSupportCIStructure hOCI)]
      exact hd_fg_e
    have hmE : M.E = σ.ground := (matroidOfCI_ground _
      (isMatroidCI_zeroSupportCIStructure hOCI)).trans σ.zeroSupportCIStructure_ground
    have h4 := hOCI.2.2.2.1.mul_nonpos f g z (insert e K₁)
    have h6 := hOCI6 (K := K₁) hef heg (Ne.symm hze) hfg (Ne.symm hzf) (Ne.symm hzg)
      (hmE ▸ hUE (Or.inl heX)) (hmE ▸ hUE (Or.inl hfX))
      (hmE ▸ hUE (Or.inr hgY)) (hmE ▸ hUE (Or.inl hzX)) (sdiff_subset.trans (hmE ▸ hUE))
      (fun h ↦ h.2 (Or.inl rfl)) (fun h ↦ h.2 (Or.inr (Or.inl rfl)))
      (fun h ↦ h.2 (Or.inr (Or.inr (Or.inl rfl)))) (fun h ↦ h.2 (Or.inr (Or.inr (Or.inr rfl))))
    rw [ev_fz_e, ev_gz_e, hXz_neg, hYz_neg] at h4
    rw [ev_fz_e, ev_fz_g, ev_gz_e, ev_gz_f, ev_fg_z, hZf, hZg, hXz_neg, hYz_neg] at h6
    have hs1 := SignedSet.mem_support_iff.mp hfX
    have hs2 := SignedSet.mem_support_iff.mp hgY
    have hs3 := SignedSet.mem_support_iff.mp (hZs.symm ▸ hzC)
    revert h4 h6 hfg_e_ne hs1 hs2 hs3
    generalize σ.eval f g (insert e K₁) = s0; generalize X f = sf; generalize Y g = sg
    generalize Z z = sz; cases s0 <;> cases sf <;> cases sg <;> cases sz <;> decide
  refine ⟨Z, hZ, fun z hzp ↦ ?_, fun z hzn ↦ ?_⟩
  · have hzC : z ∈ C := hZs ▸ mem_supp_of_pos hzp; have hp := SignedSet.mem_posSupport_iff.mp hzp
    exact ⟨(hZ_mem z hzC).imp (fun h ↦ SignedSet.mem_posSupport_iff.mpr (h.symm.trans hp))
      (fun h ↦ SignedSet.mem_posSupport_iff.mpr (h.symm.trans hp)), (he_not_C <| · ▸ hzC)⟩
  · have hzC : z ∈ C := hZs ▸ mem_supp_of_neg hzn; have hn := SignedSet.mem_negSupport_iff.mp hzn
    exact ⟨(hZ_mem z hzC).imp (fun h ↦ SignedSet.mem_negSupport_iff.mpr (h.symm.trans hn))
      (fun h ↦ SignedSet.mem_negSupport_iff.mpr (h.symm.trans hn)), (he_not_C <| · ▸ hzC)⟩

/-- Reconstruction of the unique loopless oriented matroid from `σ` satisfying `(OCI1)–(OCI6)`. -/
noncomputable def orientedMatroidOfCI (σ : OrientedCIStructure α) (hFin : σ.ground.Finite)
    (hFull : σ.IsFullOrientedMatroidCI) : OrientedMatroid α where
  ground := σ.ground; ground_finite := hFin
  circuits := circuitsOfCI σ hFin (σ.isFullOrientedMatroidCI_def ▸ hFull).1
  support_subset_ground _ hX := by
    have hsub := ((isCircuitSignature_def _ _ ▸ isCircuitSignature_circuitsOfCI σ hFin
      (σ.isFullOrientedMatroidCI_def ▸ hFull).1).1 _ hX).1.subset_ground
    rwa [matroidOfCI_ground, σ.zeroSupportCIStructure_ground] at hsub
  isSignedCircuitFamily := isSignedCircuitFamily_of_satisfiesModularElim
    (isCircuitSignature_circuitsOfCI σ hFin (σ.isFullOrientedMatroidCI_def ▸ hFull).1)
    (satisfiesModularElim_circuitsOfCI σ hFin hFull)

@[simp] lemma orientedMatroidOfCI_ground (σ : OrientedCIStructure α) (hFin : σ.ground.Finite)
    (hFull : σ.IsFullOrientedMatroidCI) :
    (orientedMatroidOfCI σ hFin hFull).ground = σ.ground := by rfl

@[simp] lemma orientedMatroidOfCI_circuits (σ : OrientedCIStructure α) (hFin : σ.ground.Finite)
    (hFull : σ.IsFullOrientedMatroidCI) :
    (orientedMatroidOfCI σ hFin hFull).circuits =
      circuitsOfCI σ hFin (σ.isFullOrientedMatroidCI_def ▸ hFull).1 := by rfl

@[simp] theorem orientedMatroidOfCI_underlyingMatroid (σ : OrientedCIStructure α)
    (hFin : σ.ground.Finite) (hFull : σ.IsFullOrientedMatroidCI) :
    (orientedMatroidOfCI σ hFin hFull).underlyingMatroid =
      matroidOfCI (σ.zeroSupportCIStructure_ground.symm ▸ hFin)
        (isMatroidCI_zeroSupportCIStructure (σ.isFullOrientedMatroidCI_def ▸ hFull).1) := by
  refine Matroid.ext_isCircuit (by simp) fun C _ ↦ ?_
  rw [OrientedMatroid.underlyingMatroid_isCircuit_iff, orientedMatroidOfCI_circuits]
  have hSig := isCircuitSignature_def _ _ ▸ isCircuitSignature_circuitsOfCI σ hFin
    (σ.isFullOrientedMatroidCI_def ▸ hFull).1
  exact ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ (hSig.1 X hX).1, fun hC ↦ hSig.2.1 C hC⟩

instance instLooplessOrientedMatroidOfCI (σ : OrientedCIStructure α) (hFin : σ.ground.Finite)
    (hFull : σ.IsFullOrientedMatroidCI) :
    (orientedMatroidOfCI σ hFin hFull).underlyingMatroid.Loopless := by
  rw [orientedMatroidOfCI_underlyingMatroid]; infer_instance

/-- Left inverse of Theorem `\label{circuitsignature}`:
`orientedCI (orientedMatroidOfCI σ ...) = σ`. -/
@[simp] theorem orientedCI_orientedMatroidOfCI (σ : OrientedCIStructure α) (hFin : σ.ground.Finite)
    (hFull : σ.IsFullOrientedMatroidCI) :
    orientedCI (orientedMatroidOfCI σ hFin hFull) = σ := by
  have hOCI := (σ.isFullOrientedMatroidCI_def ▸ hFull).1
  refine OrientedCIStructure.ext_eval (by simp) fun i j K ↦ ?_
  have hdep_iff : (matroidCI (orientedMatroidOfCI σ hFin hFull).underlyingMatroid).Dep i j K ↔
      σ.eval i j K ≠ 0 := by
    rw [orientedMatroidOfCI_underlyingMatroid, matroidCI_matroidOfCI
      (σ.zeroSupportCIStructure_ground.symm ▸ hFin) (isMatroidCI_zeroSupportCIStructure hOCI),
      σ.zeroSupportCIStructure_dep_iff]
  by_cases h0 : σ.eval i j K = 0
  · rw [(orientedCI_eval_eq_zero_iff _ i j K).mpr (by rw [hdep_iff]; exact not_not.mpr h0), h0]
  · have hdep := hdep_iff.mpr h0
    obtain ⟨_, ⟨C, hC, hijC, hCK⟩, _⟩ := (matroidCI_dep_iff_circuits
      (orientedMatroidOfCI σ hFin hFull).underlyingMatroid i j K).mp hdep
    obtain ⟨X, hX, rfl⟩ := (orientedMatroidOfCI σ hFin hFull).underlyingMatroid_isCircuit_iff.mp hC
    rw [orientedCI_eval_eq_sign_mul _ hdep hX hijC hCK]
    have hij := (mem_ciStatements_mkStmt_iff.mp hdep.1).1
    have hXci : X ∈ circuitsOfCI σ hFin hOCI := by simpa using hX
    rw [circuitsOfCI_sign_mul hFin hOCI hXci (hijC (Or.inl rfl)) (hijC (Or.inr rfl)) hij]
    have hsub : X.support \ {i, j} ⊆ K := fun x ⟨hx, hn⟩ ↦
      (hCK hx).elim (fun h ↦ (hn (Or.inl h)).elim) fun h ↦
        h.elim (fun h' ↦ (hn (Or.inr h')).elim) id
    refine (hOCI.2.2.1.eval_eq_zero_or_eq h0 (Or.inl hsub)).elim (fun h0' ↦ absurd h0' ?_) id
    rw [← circuitsOfCI_sign_mul hFin hOCI hXci (hijC (Or.inl rfl)) (hijC (Or.inr rfl)) hij]
    exact sign_mul_ne_zero_ci (SignedSet.mem_support_iff.mp (hijC (Or.inl rfl)))
      (SignedSet.mem_support_iff.mp (hijC (Or.inr rfl)))

/-- Right inverse of Theorem `\label{circuitsignature}` for loopless oriented matroids. -/
theorem orientedMatroidOfCI_orientedCI (ℳ : OrientedMatroid α) [ℳ.underlyingMatroid.Loopless] :
    orientedMatroidOfCI (orientedCI ℳ) (orientedCI_ground ℳ ▸ ℳ.ground_finite)
      (isFullOrientedMatroidCI_orientedCI ℳ) = ℳ := by
  have hFull := isFullOrientedMatroidCI_orientedCI ℳ
  have hOCI := ((orientedCI ℳ).isFullOrientedMatroidCI_def ▸ hFull).1
  have hFin : (orientedCI ℳ).ground.Finite := orientedCI_ground ℳ ▸ ℳ.ground_finite
  have hM_eq : matroidOfCI ((orientedCI ℳ).zeroSupportCIStructure_ground.symm ▸ hFin)
      (isMatroidCI_zeroSupportCIStructure hOCI) = ℳ.underlyingMatroid := by
    simpa only [zeroSupportCIStructure_orientedCI] using matroidOfCI_matroidCI ℳ.underlyingMatroid
  have hSig := isCircuitSignature_def _ _ ▸ isCircuitSignature_circuitsOfCI (orientedCI ℳ) hFin hOCI
  have heq_sign : ∀ {X Y : SignedSet α}, X ∈ circuitsOfCI (orientedCI ℳ) hFin hOCI →
      Y ∈ ℳ.circuits → X.support = Y.support → ∀ c₀ ∈ X.support, X c₀ = Y c₀ → X = Y := by
    intro X Y hX hY hsupp c₀ hc₀ hc₀_eq
    refine SignedSet.ext_of_support_subset Subset.rfl hsupp.symm.subset fun c hc ↦ ?_
    by_cases hcc₀ : c = c₀; · exact hcc₀ ▸ hc₀_eq
    have hmulX := circuitsOfCI_sign_mul hFin hOCI hX hc hc₀ hcc₀
    have hdep := dep_of_isCircuit (hM_eq ▸ (hSig.1 X hX).1) hc hc₀ hcc₀
    have hmulY := orientedCI_eval_eq_sign_mul ℳ hdep hY (hsupp ▸ pair_subset hc hc₀)
      (hsupp ▸ fun x hx ↦ by by_cases h1 : x = c <;> by_cases h2 : x = c₀ <;> simp [h1, h2, hx])
    have hEq := hmulX.trans hmulY; rw [hc₀_eq] at hEq
    have hne := SignedSet.mem_support_iff.mp (hsupp ▸ hc₀)
    have hneX := SignedSet.mem_support_iff.mp hc
    have hneY := SignedSet.mem_support_iff.mp (hsupp ▸ hc)
    revert hEq hne hneX hneY; generalize X c = a; generalize Y c = b; generalize Y c₀ = d
    cases a <;> cases b <;> cases d <;> decide
  ext1; · exact (orientedMatroidOfCI_ground _ _ _).trans (orientedCI_ground ℳ)
  ext X; simp only [orientedMatroidOfCI_circuits]
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · have hXC : ℳ.underlyingMatroid.IsCircuit X.support := hM_eq ▸ (hSig.1 X hX).1
    obtain ⟨Y₀, hY₀, hY₀s⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hXC
    obtain ⟨c₀, hc₀⟩ := hXC.nonempty
    obtain ⟨Y, hY, hYs, hYc₀⟩ := exists_circuit_eq_sign ℳ hY₀ (hY₀s.symm ▸ hc₀)
      (SignedSet.mem_support_iff.mp hc₀)
    exact (heq_sign hX hY (hYs.trans hY₀s).symm c₀ hc₀ hYc₀.symm) ▸ hY
  · have hXC : (matroidOfCI ((orientedCI ℳ).zeroSupportCIStructure_ground.symm ▸ hFin)
        (isMatroidCI_zeroSupportCIStructure hOCI)).IsCircuit X.support :=
      hM_eq ▸ ℳ.underlyingMatroid_isCircuit_iff.mpr ⟨X, hX, rfl⟩
    obtain ⟨W₀, hW₀, hW₀s⟩ := hSig.2.1 X.support hXC
    obtain ⟨c₀, hc₀⟩ := (isSignedCircuitFamily_def _ ▸ ℳ.isSignedCircuitFamily).1 X hX
    obtain ⟨W, hW, hWs, hWc₀⟩ : ∃ W ∈ circuitsOfCI (orientedCI ℳ) hFin hOCI,
        W.support = X.support ∧ W c₀ = X c₀ := by
      by_cases h : W₀ c₀ = X c₀; · exact ⟨W₀, hW₀, hW₀s, h⟩
      refine ⟨-W₀, (hSig.1 W₀ hW₀).2, (SignedSet.support_neg W₀).trans hW₀s, ?_⟩
      rw [SignedSet.neg_apply]; exact sign_neg_eq_of_ne_ci
        (SignedSet.mem_support_iff.mp (hW₀s ▸ hc₀)) (SignedSet.mem_support_iff.mp hc₀) h
    exact (heq_sign hW hX hWs c₀ (hWs ▸ hc₀) hWc₀) ▸ hW

/-- Uniqueness part of **Theorem `\label{circuitsignature}`** (paper line 256, loopless). -/
theorem existsUnique_loopless_orientedMatroid_orientedCI_eq {σ : OrientedCIStructure α}
    (hFin : σ.ground.Finite) (hFull : σ.IsFullOrientedMatroidCI) :
    ∃! ℳ : OrientedMatroid α, ℳ.underlyingMatroid.Loopless ∧ orientedCI ℳ = σ :=
  ⟨orientedMatroidOfCI σ hFin hFull, ⟨inferInstance, orientedCI_orientedMatroidOfCI σ hFin hFull⟩,
    fun _ ⟨_, hEq⟩ ↦ hEq ▸ (orientedMatroidOfCI_orientedCI _).symm⟩

/-- Explicit 1-to-1 correspondence (**Theorem `\label{circuitsignature}`**, lines 244–261) between
loopless oriented matroids on a finite ground set `E` and oriented CI-structures on `E` satisfying
`(OCI1)–(OCI6)`. -/
noncomputable def orientedMatroidCIBijection (E : Set α) (hE : E.Finite) :
    {ℳ : OrientedMatroid α // ℳ.ground = E ∧ ℳ.underlyingMatroid.Loopless} ≃
      {σ : OrientedCIStructure α // σ.ground = E ∧ σ.IsFullOrientedMatroidCI} where
  toFun ℳ := ⟨orientedCI ℳ.1, (orientedCI_ground ℳ.1).trans ℳ.2.1,
    isFullOrientedMatroidCI_orientedCI ℳ.1⟩
  invFun σ := ⟨orientedMatroidOfCI σ.1 (σ.2.1.symm ▸ hE) σ.2.2,
    (orientedMatroidOfCI_ground _ _ _).trans σ.2.1, inferInstance⟩
  left_inv ℳ := by ext1; have := ℳ.2.2; exact orientedMatroidOfCI_orientedCI ℳ.1
  right_inv σ := by ext1; exact orientedCI_orientedMatroidOfCI σ.1 (σ.2.1.symm ▸ hE) σ.2.2

/-- Non-injectivity of `orientedCI` without looplessness (erratum note on paper line 256):
`U_{0,1}` (single loop `{0}±`) and `U_{1,1}` (empty circuits) are distinct oriented matroids on
`Fin 1` with the same oriented CI-structure. -/
theorem exists_ne_orientedMatroid_orientedCI_eq :
    ∃ ℳ₀ ℳ₁ : OrientedMatroid (Fin 1), ℳ₀.ground = Set.univ ∧ ℳ₁.ground = Set.univ ∧
      ℳ₀ ≠ ℳ₁ ∧ orientedCI ℳ₀ = orientedCI ℳ₁ := by
  let x₀ : SignedSet (Fin 1) := ⟨fun _ ↦ 1⟩
  let ℳ₀ : OrientedMatroid (Fin 1) :=
    { ground := Set.univ, ground_finite := Set.finite_univ, circuits := {x₀, -x₀}
      support_subset_ground := fun _ _ ↦ subset_univ _
      isSignedCircuitFamily := isSignedCircuitFamily_def _ ▸
        ⟨fun X hX ↦ ⟨0, by rcases hX with rfl | rfl <;> simp [x₀]⟩,
         fun X hX ↦ by rcases hX with rfl | rfl; exacts [Or.inr rfl, Or.inl (neg_neg x₀)],
         fun X hX Y hY _ ↦ by rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> tauto,
         fun X hX Y hY hne e ⟨hep, hen⟩ ↦ by
           rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
           · exact absurd (SignedSet.mem_posSupport_iff.mp hep)
               (by rw [SignedSet.mem_negSupport_iff.mp hen]; decide)
           · exact (hne (neg_neg x₀).symm).elim
           · exact (hne rfl).elim
           · exact absurd (SignedSet.mem_posSupport_iff.mp hep)
               (by rw [SignedSet.mem_negSupport_iff.mp hen]; decide)⟩ }
  let ℳ₁ : OrientedMatroid (Fin 1) :=
    { ground := Set.univ, ground_finite := Set.finite_univ, circuits := ∅
      support_subset_ground := fun _ h ↦ h.elim
      isSignedCircuitFamily := isSignedCircuitFamily_def _ ▸
        ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩ }
  refine ⟨ℳ₀, ℳ₁, rfl, rfl, fun hEq ↦ ?_, OrientedCIStructure.ext_eval rfl fun i j K ↦ ?_⟩
  · have hx : x₀ ∈ ℳ₀.circuits := Or.inl rfl; rw [hEq] at hx; exact notMem_empty x₀ hx
  · obtain rfl := Subsingleton.elim i j
    have hnot : ∀ {ℳ : OrientedMatroid (Fin 1)},
        CIStatement.mkStmt i i K ∉ ciStatements (orientedCI ℳ).ground := fun h ↦
      (mem_ciStatements_mkStmt_iff.mp h).1 rfl
    rw [OrientedCIStructure.eval_eq_zero_of_notMem hnot,
      OrientedCIStructure.eval_eq_zero_of_notMem hnot]

private def altBad4 : Fin 4 → Fin 4 → SignType :=
  ![ ![1, 1, 1, -1], ![-1, 1, 1, 1], ![1, 1, 1, 1], ![-1, 1, -1, 1] ]

private noncomputable def badOCI4Fun (s : CIStatement (Fin 4)) : SignType := by
  classical
  let g (k : Fin 4) : SignType := Sym2.lift ⟨fun i j ↦ -altBad4 k i * altBad4 k j,
    fun i j ↦ by simp only [neg_mul]; rw [mul_comm (altBad4 k i)]⟩ s.pair
  exact if s ∈ ciStatements Set.univ ∧ s.cond.ncard = 1 then
    if (0 : Fin 4) ∈ s.cond then g 0 else if (1 : Fin 4) ∈ s.cond then g 1
    else if (2 : Fin 4) ∈ s.cond then g 2 else if (3 : Fin 4) ∈ s.cond then g 3 else 0
  else 0

private noncomputable def badOCI4 : OrientedCIStructure (Fin 4) where
  ground := Set.univ; toFun := badOCI4Fun
  zero_outside s hs := by classical simp [badOCI4Fun, hs]

private lemma badOCI4_eval_singleton {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    badOCI4.eval i j {k} = -altBad4 k i * altBad4 k j := by
  classical
  have hs : CIStatement.mkStmt i j ({k} : Set (Fin 4)) ∈ ciStatements Set.univ :=
    mem_ciStatements_mkStmt_iff.mpr ⟨hij, mem_univ _, mem_univ _, subset_univ _,
      by simp [hik], by simp [hjk]⟩
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [OrientedCIStructure.eval_def, badOCI4, badOCI4Fun, hs, Sym2.lift_mk]

private lemma altBad4_ne_zero (k i : Fin 4) : altBad4 k i ≠ 0 := by
  fin_cases k <;> fin_cases i <;> decide

private lemma badOCI4_eval_singleton_ne_zero {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : badOCI4.eval i j {k} ≠ 0 := by
  rw [badOCI4_eval_singleton hij hik hjk]
  have hi := altBad4_ne_zero k i; have hj := altBad4_ne_zero k j
  revert hi hj; cases altBad4 k i <;> cases altBad4 k j <;> decide

private lemma badOCI4_eval_of_ncard_ne {i j : Fin 4} {K : Set (Fin 4)} (h : K.ncard ≠ 1) :
    badOCI4.eval i j K = 0 := by
  classical simp [OrientedCIStructure.eval_def, badOCI4, badOCI4Fun, h]

/-- Discrepancy witness for lines 244–261 and line 317: `badOCI4` on `Fin 4` satisfies
`(OCI1)–(OCI5)` (`IsOrientedMatroidCI`) yet violates `(OCI6)` at `(0, 1, 2, 3, ∅)`, so it does not
equal `orientedCI ℳ` for any oriented matroid `ℳ`. -/
theorem erratum_exists_isOrientedMatroidCI_not_orientedCI :
    ∃ σ : OrientedCIStructure (Fin 4), σ.ground = Set.univ ∧ σ.IsOrientedMatroidCI ∧
      ¬ ∃ ℳ : OrientedMatroid (Fin 4), orientedCI ℳ = σ := by
  refine ⟨badOCI4, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, fun ⟨ℳ, hℳ⟩ ↦ ?_⟩
  · intro i j l K L _ _ _ _ _ _ _ _ _ _ hjK _ _ _ _ hne
    have hK1 : K.ncard = 1 := by_contra fun h ↦ hne (badOCI4_eval_of_ncard_ne h)
    apply badOCI4_eval_of_ncard_ne
    have hc := ncard_le_ncard (insert_subset_insert (a := j)
      (subset_union_left : K ⊆ K ∪ L)) (toFinite (insert j (K ∪ L)))
    rw [ncard_insert_of_notMem hjK (toFinite _), hK1] at hc; omega
  · intro i j l K hij hil hjl _ _ _ _ hiK hjK hlK h1 h2
    have hdisj : Disjoint K {i, j, l} := disjoint_left.mpr fun _ _ h ↦ by
      rcases h with rfl | rfl | rfl <;> contradiction
    have hcard_tri : ({i, j, l} : Set (Fin 4)).ncard = 3 := by
      rw [ncard_insert_of_notMem (by simp [hij, hil]), ncard_pair hjl]
    have hsum := (ncard_union_eq hdisj (toFinite K) (toFinite {i, j, l})).symm
    have hle4 : (K ∪ {i, j, l}).ncard ≤ 4 := by
      simpa using ncard_le_ncard (subset_univ (K ∪ {i, j, l})) (toFinite _)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : K.ncard ≤ 1) with h0 | h1c
    · rw [(ncard_eq_zero (toFinite K)).mp h0, insert_empty_eq] at h2
      exact absurd h2 (badOCI4_eval_singleton_ne_zero hil hij (Ne.symm hjl))
    · obtain ⟨k, hKk⟩ := ncard_eq_one.mp h1c; rw [hKk] at h1
      exact absurd h1 (badOCI4_eval_singleton_ne_zero hij (fun h ↦ hiK (hKk ▸ h ▸ rfl))
        (fun h ↦ hjK (hKk ▸ h ▸ rfl)))
  · intro i j K L _ _ hne hsub
    by_cases hL1 : L.ncard = 1
    · have hK1 : K.ncard = 1 := by_contra fun h ↦ hne (badOCI4_eval_of_ncard_ne h)
      have hLK : L = K := hsub.elim (fun h ↦ eq_of_subset_of_ncard_le h (by omega) (toFinite K))
        (fun h ↦ (eq_of_subset_of_ncard_le h (by omega) (toFinite L)).symm)
      exact Or.inr (congrArg (badOCI4.eval i j) hLK)
    · exact Or.inl (badOCI4_eval_of_ncard_ne hL1)
  · intro i j l K hij hil hjl _ _ _ _ hiK hjK hlK
    by_cases hK1 : K.ncard = 1
    · obtain ⟨k, rfl⟩ := ncard_eq_one.mp hK1
      rw [badOCI4_eval_singleton hil (fun h ↦ hiK (h ▸ rfl)) (fun h ↦ hlK (h ▸ rfl)),
        badOCI4_eval_singleton hij (fun h ↦ hiK (h ▸ rfl)) (fun h ↦ hjK (h ▸ rfl)),
        badOCI4_eval_singleton hjl (fun h ↦ hjK (h ▸ rfl)) (fun h ↦ hlK (h ▸ rfl))]
      generalize altBad4 k i = a; generalize altBad4 k j = b; generalize altBad4 k l = c
      cases a <;> cases b <;> cases c <;> decide
    · simp [badOCI4_eval_of_ncard_ne hK1]
  · intro i j l K hij hil hjl _ _ _ _ hiK hjK hlK
    by_cases hKe : K = ∅
    · subst hKe; simp only [insert_empty_eq]
      rw [badOCI4_eval_singleton hil hij (Ne.symm hjl), badOCI4_eval_singleton hij hil hjl,
        badOCI4_eval_singleton hjl (Ne.symm hij) (Ne.symm hil)]
      fin_cases i <;> fin_cases j <;> fin_cases l <;> first | contradiction | decide
    · obtain ⟨x, hxK⟩ := nonempty_iff_ne_empty.mpr hKe
      have hne1 : (insert j K).ncard ≠ 1 := by
        rw [ncard_insert_of_notMem hjK (toFinite K)]
        have := (ncard_pos (toFinite K)).mpr ⟨x, hxK⟩; omega
      simp [badOCI4_eval_of_ncard_ne hne1]
  · have h6 := (isFullOrientedMatroidCI_orientedCI ℳ).2; rw [hℳ] at h6
    have hinst := h6 (i := 0) (j := 1) (k := 2) (l := 3) (K := ∅) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (mem_univ _) (mem_univ _) (mem_univ _)
      (mem_univ _) (subset_univ _) (notMem_empty _) (notMem_empty _) (notMem_empty _)
      (notMem_empty _)
    simp only [insert_empty_eq,
      badOCI4_eval_singleton (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
      badOCI4_eval_singleton (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide),
      badOCI4_eval_singleton (i := 1) (j := 3) (k := 0) (by decide) (by decide) (by decide),
      badOCI4_eval_singleton (i := 1) (j := 3) (k := 2) (by decide) (by decide) (by decide),
      badOCI4_eval_singleton (i := 2) (j := 3) (k := 0) (by decide) (by decide) (by decide),
      badOCI4_eval_singleton (i := 2) (j := 3) (k := 1) (by decide) (by decide) (by decide)]
      at hinst
    revert hinst; decide

end Reconstruction

end Papers.arxiv_2303_06668
