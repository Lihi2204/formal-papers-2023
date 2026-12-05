module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11634.SymmetricForcing
public import Papers.arxiv_2309_11634.ZFTheory

/-!
# Symmetric Submodel as a Transitive Model of ZF

Proof that the hereditarily symmetric submodel `symSubmodel n M₀ G` over Cohen's $n$-socks
forcing poset (`cohenSocksPoset n`) satisfies Comprehension, Power Set, Rudimentary Closure, and
Replacement, hence forms a transitive `ZF`-model class modeling `zfTheory` (`arXiv:2309.11634`).

## Source correspondence
- `conway_dividing.tex`: §2 `thm-sock_division` (lines 111–114)
  verification that the symmetric submodel $M_0[G]_{\mathrm{HS}}$ is a transitive model of
  $\mathrm{ZF}$.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language
open ZFClass (StDef pair_left_mem pair_right_mem)

/-! ### 1. Ground Embeddings and Support Helpers -/

/-- Every ground-model set `x ∈ M₀` belongs to `symSubmodel n M₀ G` via `checkName`. -/
theorem checkName_mem_symSubmodel {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    {x : ZFSet.{0}} (hx : x ∈ M₀) : x ∈ symSubmodel n M₀ G :=
  mem_symSubmodel_iff.mpr
    ⟨ZFSet.checkName cohenSocksOne x, hZF.stChckNam_mem (cohenSocksOne_mem hZF) hx,
      isHS_checkName n x, ZFSet.nameVal_checkName hG.2.1 x⟩

/-- The finite ordinals set `ZFSet.omega` belongs to `symSubmodel n M₀ G`. -/
theorem omega_mem_symSubmodel {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    ZFSet.omega.{0} ∈ symSubmodel n M₀ G :=
  checkName_mem_symSubmodel hZF hG hZF.isRudimentaryClosed.omega_mem

/-- Every standard finite ordinal `natZF k` belongs to `symSubmodel n M₀ G`. -/
theorem natZF_mem_symSubmodel {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    (k : ℕ) : natZF k ∈ symSubmodel n M₀ G :=
  checkName_mem_symSubmodel hZF hG (vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega k))

private lemma mem_dom_isHS {n : ℕ} {τ π : ZFSet.{0}} (hτ : IsHS n τ) (hπ : π ∈ τ.dom) :
    IsHS n π := by
  obtain ⟨s, hπs⟩ := ZFSet.mem_dom_iff.mp hπ
  obtain ⟨σ, _, hEq, _, hσ⟩ := (isHS_iff.mp hτ).1 (ZFSet.pair π s) hπs
  exact (ZFSet.pair_injective hEq).1 ▸ hσ

private lemma mem_dom_actName_of_sym {n : ℕ} {g : GPerm n} {τ π : ZFSet.{0}}
    (hτ : IsHS n τ) (hg : actName n g τ = τ) (hπ : π ∈ τ.dom) :
    actName n g π ∈ τ.dom := by
  obtain ⟨s, hπs⟩ := ZFSet.mem_dom_iff.mp hπ
  obtain ⟨σ, p, hEq, hpP, _⟩ := (isHS_iff.mp hτ).1 (ZFSet.pair π s) hπs
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
  exact ZFSet.mem_dom_iff.mpr
    ⟨actCond n g s, hg ▸ mem_actName_iff.mpr (.inl ⟨π, s, hπs, hpP, rfl⟩)⟩

private lemma stDef_forcesHS_snoc1 {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ)
    {k : ℕ} (φ : Language.set.BoundedFormula Empty (k + 1)) (τs : Fin k → M₀) :
    M₀.StDef 2 (fun ys ↦ ForcesHS n M₀ Empty.elim φ (ys 0).1 (Fin.snoc τs (ys 1))) :=
  (isDef_forcesHS_fixed_snoc hZF n Empty.elim φ τs).relabel ![1, 0]

private lemma stDef_forcesHS_snoc2 {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ)
    {k : ℕ} (φ : Language.set.BoundedFormula Empty (k + 2)) (τs : Fin k → M₀) :
    M₀.StDef 3 (fun ys ↦
      ForcesHS n M₀ Empty.elim φ (ys 0).1 (Fin.snoc (Fin.snoc τs (ys 1)) (ys 2))) := by
  have h0 := isDef_forcesHS hZF n φ Empty.elim
  let rec fixPref : ∀ j : ℕ, (hj : j ≤ k) →
      M₀.StDef (j + 3) (fun zs ↦ ForcesHS n M₀ Empty.elim φ (zs 0).1
        (Fin.snoc (Fin.snoc (fun i : Fin k ↦
          if h : i.1 < j then zs ⟨i.1 + 3, by omega⟩ else τs i) (zs 1)) (zs 2))) := by
    intro j hj
    by_cases hjk : j = k
    · cases hjk.symm
      let idx : Fin (k + 3) → Fin (k + 3) := fun r ↦
        if r.1 = 0 then 0 else if h : r.1 < k + 1 then ⟨r.1 + 2, by omega⟩
        else if r.1 = k + 1 then 1 else 2
      refine (h0.relabel idx).congr fun zs ↦ iff_of_eq <| congrArg _ (funext fun i ↦ ?_)
      refine Fin.lastCases (by simp [idx, Fin.snoc_last])
        (Fin.lastCases (by simp [idx, Fin.snoc_castSucc, Fin.snoc_last]) fun r ↦
          by simp [idx, Fin.snoc_castSucc, r.2]) i
    · have hlt : j < k := lt_of_le_of_ne hj hjk
      let idx : Fin (j + 4) → Fin (j + 4) := fun r ↦
        if h : r.1 < j + 3 then ⟨r.1 + 1, by omega⟩ else 0
      refine (((fixPref (j + 1) hlt).relabel idx).fix (τs ⟨j, hlt⟩)).congr fun zs ↦ ?_
      have h0' : Matrix.vecCons (τs ⟨j, hlt⟩) zs (idx 0) = zs 0 := rfl
      have h1' : Matrix.vecCons (τs ⟨j, hlt⟩) zs (idx 1) = zs 1 := by
        have hidx1 : idx 1 = (1 : Fin (j + 3)).succ :=
          Fin.ext (by simp [idx, Nat.mod_eq_of_lt (show 1 < j + 4 by omega),
            Nat.mod_eq_of_lt (show 2 < j + 4 by omega)])
        rw [hidx1, Matrix.cons_val_succ]
      have h2' : Matrix.vecCons (τs ⟨j, hlt⟩) zs (idx 2) = zs 2 := by
        have hidx2 : idx 2 = (2 : Fin (j + 3)).succ :=
          Fin.ext (by simp [idx, Nat.mod_eq_of_lt (show 2 < j + 4 by omega)])
        rw [hidx2, Matrix.cons_val_succ]
      have hfun : (fun i : Fin k ↦
          if h : i.1 < j + 1 then Matrix.vecCons (τs ⟨j, hlt⟩) zs (idx ⟨i.1 + 3, by omega⟩)
          else τs i) =
          (fun i : Fin k ↦ if h : i.1 < j then zs ⟨i.1 + 3, by omega⟩ else τs i) := by
        funext i; by_cases hij : i.1 < j
        · have hij1 : i.1 < j + 1 := by omega
          have hlt3 : i.1 + 3 < j + 3 := by omega
          simp only [hij, hij1, ↓reduceDIte, idx, hlt3]; rfl
        · by_cases heq : i.1 = j
          · have hij1 : i.1 < j + 1 := by omega
            have hnlt3 : ¬ i.1 + 3 < j + 3 := by omega
            simp only [hij, hij1, ↓reduceDIte, idx, hnlt3, Matrix.cons_val_zero]
            exact congrArg τs (Fin.ext heq.symm)
          · have hij1 : ¬ i.1 < j + 1 := by omega
            simp only [hij, hij1, ↓reduceDIte]
      simp only [Function.comp_apply, h0', h1', h2', hfun]
  exact (fixPref 0 (Nat.zero_le k)).congr fun zs ↦ by
    have hfun : (fun i : Fin k ↦ if h : i.1 < 0 then zs ⟨i.1 + 3, by omega⟩ else τs i) = τs :=
      funext fun i ↦ dite_eq_right (fun h ↦ (Nat.not_lt_zero i.1 h).elim)
    rw [hfun]

private lemma fin_append_snoc1 {α : Type*} {k : ℕ} (p : Fin k → α) (a : α) :
    Fin.append p ![a] = Fin.snoc p a := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd 1 j = j.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [Fin.append_right, show Fin.natAdd k 0 = Fin.last k from Fin.ext rfl, Fin.snoc_last]; rfl

private lemma fin_append_snoc2 {α : Type*} {k : ℕ} (p : Fin k → α) (a b : α) :
    Fin.append p ![a, b] = Fin.snoc (Fin.snoc p a) b := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd 2 j = j.castSucc.castSucc from Fin.ext rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc]
  · fin_cases j
    · rw [Fin.append_right, show Fin.natAdd k ⟨0, by omega⟩ = (Fin.last k).castSucc from
        Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_last]; rfl
    · rw [Fin.append_right, show Fin.natAdd k ⟨1, by omega⟩ = Fin.last (k + 1) from
        Fin.ext rfl, Fin.snoc_last]; rfl

private lemma stDef_forcesMem_fixed {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ) (τ : M₀) :
    M₀.StDef 2 (fun ys ↦
      ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n) (ys 0).1 (ys 1).1 τ.1) :=
  ((((ZFClass.isDef_forcesMem hZF).relabel (![0, 1, 3, 4, 2] : Fin 5 → Fin 5)).fix
    ⟨cohenSocksPoset n, cohenSocksPoset_mem hZF n⟩).fix
      ⟨cohenSocksLe n, cohenSocksLe_mem hZF n⟩).fix τ

private lemma isHS_prod_singleton_one {n : ℕ} {S : ZFSet.{0}} {E : Finset (ℕ × Fin n × ℕ)}
    (hHS : ∀ σ ∈ S, IsHS n σ)
    (hinv : ∀ g ∈ fixSubgroup n E, ∀ σ ∈ S, actName n g σ ∈ S) :
    IsHS n (S.prod {cohenSocksOne}) := by
  have hP := isZFForcingPoset_cohenSocks n
  rw [isHS_iff, hasFiniteSupport_iff]
  refine ⟨fun z hz ↦ ?_, ⟨E, isSym_iff.mpr fun g hg ↦ ZFSet.ext fun z ↦ ?_⟩⟩
  · obtain ⟨σ, hσS, p, hp, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain rfl := ZFSet.mem_singleton.mp hp
    exact ⟨σ, cohenSocksOne, rfl, hP.1, hHS σ hσS⟩
  · constructor
    · intro hz
      rcases mem_actName_iff.mp hz with ⟨σ, p, hmem, _, rfl⟩ | ⟨hw, hnot⟩
      · obtain ⟨hσS, hp1⟩ := ZFSet.pair_mem_prod.mp hmem
        obtain rfl := ZFSet.mem_singleton.mp hp1
        have h1 : actCond n g cohenSocksOne = cohenSocksOne := by
          rw [cohenSocksOne_def, actCond_empty]
        rw [h1]; exact ZFSet.pair_mem_prod.mpr ⟨hinv g hg σ hσS, ZFSet.mem_singleton.mpr rfl⟩
      · obtain ⟨σ, _, p, hp1, rfl⟩ := ZFSet.mem_prod.mp hw
        obtain rfl := ZFSet.mem_singleton.mp hp1
        exact (hnot ⟨σ, cohenSocksOne, rfl, hP.1⟩).elim
    · intro hz
      obtain ⟨σ, hσS, p, hp1, rfl⟩ := ZFSet.mem_prod.mp hz
      obtain rfl := ZFSet.mem_singleton.mp hp1
      refine (pair_mem_actName_iff hP.1).mpr ?_
      have h1 : actCond n g⁻¹ cohenSocksOne = cohenSocksOne := by
        rw [cohenSocksOne_def, actCond_empty]
      rw [h1]
      exact ZFSet.pair_mem_prod.mpr ⟨hinv g⁻¹ (inv_mem hg) σ hσS, ZFSet.mem_singleton.mpr rfl⟩

/-! ### 2. Comprehension in `symSubmodel n M₀ G` -/

/-- Relativized Comprehension holds in `symSubmodel n M₀ G`. -/
theorem symSubmodel_satisfiesComprehension {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    (symSubmodel n M₀ G).SatisfiesComprehension := by
  classical
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hP := isZFForcingPoset_cohenSocks n
  have hpM := cohenSocksPoset_mem hZF n; have hleM := cohenSocksLe_mem hZF n
  rw [ZFClass.satisfiesComprehension_iff_boundedFormula]
  intro x hxM φ
  obtain ⟨τ, hτM, hτHS, rfl⟩ := mem_symSubmodel_iff.mp hxM
  obtain ⟨k, p, ψ, hψ⟩ := boundedFormula_factor_params φ
  have hτsEx : ∀ i : Fin k, ∃ η : M₀, IsHS n η.1 ∧ ZFSet.nameVal G η.1 = (p i).1 := fun i ↦
    let ⟨η, hηM, hηHS, hηval⟩ := mem_symSubmodel_iff.mp (p i).2; ⟨⟨η, hηM⟩, hηHS, hηval⟩
  let τs : Fin k → M₀ := fun i ↦ (hτsEx i).choose
  have hτsHS : ∀ i : Fin k, IsHS n (τs i).1 := fun i ↦ (hτsEx i).choose_spec.1
  have hτsVal : ∀ i : Fin k, ZFSet.nameVal G (τs i).1 = (p i).1 :=
    fun i ↦ (hτsEx i).choose_spec.2
  have hdomM : τ.dom ∈ M₀ := hZF.stDmMem hτM
  let Q : ZFSet.{0} → Prop := fun z ↦
    ∃ π r : M₀, z = ZFSet.pair π.1 r.1 ∧ π.1 ∈ τ.dom ∧ r.1 ∈ cohenSocksPoset n ∧
      ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n) r.1 π.1 τ ∧
      ForcesHS n M₀ Empty.elim ψ r.1 (Fin.snoc τs π)
  have hQDef : M₀.StDef 1 (fun xs ↦ Q (xs 0).1) :=
    StDef.ex (StDef.ex (((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).and
      ((StDef.of_mem_const 1 ⟨τ.dom, hdomM⟩).and ((StDef.of_mem_const 0 ⟨cohenSocksPoset n,
        hpM⟩).and (((stDef_forcesMem_fixed hZF n ⟨τ, hτM⟩).relabel ![0, 1]).and
          ((stDef_forcesHS_snoc1 hZF n ψ τs).relabel ![0, 1]))))))
  let σ : ZFSet.{0} := (τ.dom.prod (cohenSocksPoset n)).sep Q
  have hσM : σ ∈ M₀ := hQDef.sep_mem htr hZF.satisfiesComprehension (hrud.prod_mem hdomM hpM)
  have hσHS : IsHS n σ := by
    rw [isHS_iff, hasFiniteSupport_iff]
    refine ⟨fun z hz ↦ let ⟨_, π, r, hEq, hπdom, hrP, _⟩ := ZFSet.mem_sep.mp hz
      ⟨π.1, r.1, hEq, hrP, mem_dom_isHS hτHS hπdom⟩, ?_⟩
    obtain ⟨Eτ, hEτ⟩ := hasFiniteSupport_iff.mp (isHS_iff.mp hτHS).2
    have hEi : ∀ i : Fin k, ∃ E, IsSym n E (τs i).1 :=
      fun i ↦ hasFiniteSupport_iff.mp (isHS_iff.mp (hτsHS i)).2
    let E : Finset (ℕ × Fin n × ℕ) := Eτ ∪ Finset.univ.biUnion fun i ↦ (hEi i).choose
    refine ⟨E, isSym_iff.mpr fun g hg ↦ ZFSet.ext fun z ↦ ?_⟩
    have hstep : ∀ h : GPerm n, h ∈ fixSubgroup n E → ∀ π r : ZFSet.{0},
        ZFSet.pair π r ∈ σ → ZFSet.pair (actName n h π) (actCond n h r) ∈ σ := by
      intro h hh π r hmem
      obtain ⟨_, π', r', hEq, hπdom, hrP, hfm, hF⟩ := ZFSet.mem_sep.mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hhτ : actName n h τ = τ :=
        isSym_iff.mp hEτ h (Subgroup.mem_inf.mp (fixSubgroup_union n Eτ _ ▸ hh)).1
      have hhτs : ∀ i : Fin k, actNameM hZF h (τs i) = τs i := fun i ↦ Subtype.ext <| by
        rw [coe_actNameM]; refine isSym_iff.mp (hEi i).choose_spec h (mem_fixSubgroup_iff.mpr
          fun t ht ↦ mem_fixSubgroup_iff.mp hh t ((Finset.subset_biUnion_of_mem
            (fun i ↦ (hEi i).choose) (Finset.mem_univ i)).trans Finset.subset_union_right ht))
      have hsnoc : actNameM hZF h ∘ Fin.snoc τs π' = Fin.snoc τs (actNameM hZF h π') := by
        funext j; exact Fin.lastCases (by simp) (fun i ↦ by simp [hhτs i]) j
      have hF' := (forcesHS_actName hZF h (v := Empty.elim) (φ := ψ)
        (p := r'.1) (xs := Fin.snoc τs π')).mp hF
      rw [show actNameM hZF h ∘ (Empty.elim : Empty → M₀) = Empty.elim from funext fun e ↦ e.elim,
        hsnoc] at hF'
      exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨mem_dom_actName_of_sym hτHS hhτ hπdom, actCond_mem_poset h hrP⟩,
        actNameM hZF h π', ⟨actCond n h r'.1, htr.mem_of_mem hpM (actCond_mem_poset h hrP)⟩,
        by simp only [coe_actNameM],
        by simpa only [coe_actNameM] using mem_dom_actName_of_sym hτHS hhτ hπdom,
        actCond_mem_poset h hrP,
        by simpa only [coe_actNameM, hhτ] using (stFrcsMem_actName h).mp hfm, hF'⟩
    constructor
    · intro hz
      rcases mem_actName_iff.mp hz with ⟨π, r, hmem, _, rfl⟩ | ⟨hw, hnot⟩
      · exact hstep g hg π r hmem
      · obtain ⟨_, π, r, hEq, _, hrP, _⟩ := ZFSet.mem_sep.mp hw
        exact (hnot ⟨π.1, r.1, hEq, hrP⟩).elim
    · intro hz
      obtain ⟨_, π, r, rfl, _, hrP, _⟩ := ZFSet.mem_sep.mp hz
      exact (pair_mem_actName_iff hrP).mpr (hstep g⁻¹ (inv_mem hg) π.1 r.1 hz)
  refine mem_symSubmodel_iff.mpr ⟨σ, hσM, hσHS, ZFSet.ext fun z ↦ ?_⟩
  rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sep]
  constructor
  · rintro ⟨π, r, hrG, hmem, rfl⟩
    obtain ⟨_, π', r', hEq, hπdom, _, hfm, hF⟩ := ZFSet.mem_sep.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hzx : ZFSet.nameVal G π'.1 ∈ ZFSet.nameVal G τ :=
      (ZFClass.forcesMem_truth_iff hZF hP hpM hleM hG π'.2 hτM).mpr ⟨r'.1, hrG, hfm⟩
    have hzM : ZFSet.nameVal G π'.1 ∈ symSubmodel n M₀ G :=
      mem_symSubmodel_iff.mpr ⟨π'.1, π'.2, mem_dom_isHS hτHS hπdom, rfl⟩
    let zS : ↥(symSubmodel n M₀ G) := ⟨ZFSet.nameVal G π'.1, hzM⟩
    let pS : Fin (k + 1) → ↥(symSubmodel n M₀ G) := Fin.snoc p zS
    have hsnocHS : ∀ i : Fin (k + 1), IsHS n ((Fin.snoc τs π' : Fin (k + 1) → M₀) i).1 :=
      Fin.lastCases (by simpa only [Fin.snoc_last] using mem_dom_isHS hτHS hπdom)
        (fun j ↦ by simpa only [Fin.snoc_castSucc] using hτsHS j)
    have hsnocVal : ∀ i : Fin (k + 1),
        ZFSet.nameVal G ((Fin.snoc τs π' : Fin (k + 1) → M₀) i).1 = (pS i).1 :=
      Fin.lastCases (by simp [pS, zS])
        (fun j ↦ by simpa only [pS, Fin.snoc_castSucc] using hτsVal j)
    refine ⟨hzx, hzM, ?_⟩
    rw [← (hψ id ![zS]), fin_append_snoc1]
    exact (forcesHS_truth_iff_of_val hZF hG ψ (v := Empty.elim) (fun e ↦ e.elim)
      (vG := Empty.elim) (fun e ↦ e.elim) hsnocHS hsnocVal).mpr ⟨r'.1, hrG, hF⟩
  · rintro ⟨hzx, hzM, hφ⟩
    obtain ⟨π, s, _, hπs, hπz⟩ := ZFSet.mem_nameVal_iff.mp hzx
    have hπdom : π ∈ τ.dom := ZFSet.mem_dom_iff.mpr ⟨s, hπs⟩
    have hπM : π ∈ M₀ := htr.mem_of_mem hdomM hπdom
    have hπHS : IsHS n π := mem_dom_isHS hτHS hπdom
    obtain ⟨p₁, hp₁G, hfm⟩ :=
      (ZFClass.forcesMem_truth_iff hZF hP hpM hleM hG hπM hτM).mp (hπz.symm ▸ hzx)
    let zS : ↥(symSubmodel n M₀ G) := ⟨z, hzM⟩
    let pS : Fin (k + 1) → ↥(symSubmodel n M₀ G) := Fin.snoc p zS
    have hψR : ψ.Realize Empty.elim pS := by
      dsimp only [pS]; rw [← fin_append_snoc1]; exact (hψ id ![zS]).mpr hφ
    have hsnocHS : ∀ i : Fin (k + 1),
        IsHS n ((Fin.snoc τs (⟨π, hπM⟩ : M₀) : Fin (k + 1) → M₀) i).1 :=
      Fin.lastCases (by simpa only [Fin.snoc_last] using hπHS)
        (fun j ↦ by simpa only [Fin.snoc_castSucc] using hτsHS j)
    have hsnocVal : ∀ i : Fin (k + 1),
        ZFSet.nameVal G ((Fin.snoc τs (⟨π, hπM⟩ : M₀) : Fin (k + 1) → M₀) i).1 = (pS i).1 :=
      Fin.lastCases (by simpa only [pS, Fin.snoc_last] using hπz)
        (fun j ↦ by simpa only [pS, Fin.snoc_castSucc] using hτsVal j)
    obtain ⟨p₂, hp₂G, hF⟩ :=
      (forcesHS_truth_iff_of_val hZF hG ψ (v := Empty.elim) (fun e ↦ e.elim) (vG := Empty.elim)
        (fun e ↦ e.elim) hsnocHS hsnocVal).mp hψR
    obtain ⟨r, hrG, hrp₁, hrp₂⟩ := hG.2.2.2.1 p₁ hp₁G p₂ hp₂G
    have hrP := hG.1 r hrG
    exact ⟨π, r, hrG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπdom, hrP⟩,
      ⟨π, hπM⟩, ⟨r, htr.mem_of_mem hpM hrP⟩, rfl, hπdom, hrP,
      hfm.mono hP hrP hrp₁, hF.mono hrP hrp₂⟩, hπz⟩

/-! ### 3. Power Set in `symSubmodel n M₀ G` -/

/-- Relativized Power Set holds in `symSubmodel n M₀ G`. -/
theorem symSubmodel_satisfiesPowerset {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    (symSubmodel n M₀ G).SatisfiesPowerset := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hP := isZFForcingPoset_cohenSocks n
  have hpM := cohenSocksPoset_mem hZF n; have hleM := cohenSocksLe_mem hZF n
  have hcompG := symSubmodel_satisfiesComprehension hZF hG
  have htrG := symSubmodel_isTransitiveClass (n := n) htr G
  intro x hxM
  obtain ⟨τ, hτM, hτHS, rfl⟩ := mem_symSubmodel_iff.mp hxM
  let A : ZFSet.{0} := τ.dom
  have hAM : A ∈ M₀ := hZF.stDmMem hτM
  let S : ZFSet.{0} := (M₀.powersetIn (A.prod (cohenSocksPoset n))).sep (IsHS n)
  have hSM : S ∈ M₀ := (isDef_isHS hZF n).sep_mem htr hZF.satisfiesComprehension
    (hZF.powersetIn_mem (hrud.prod_mem hAM hpM))
  let PName : ZFSet.{0} := S.prod {cohenSocksOne}
  have hPNameM : PName ∈ M₀ := hrud.prod_mem hSM (hrud.singleton_mem (cohenSocksOne_mem hZF))
  have hPNameHS : IsHS n PName := by
    obtain ⟨Eτ, hEτ⟩ := hasFiniteSupport_iff.mp (isHS_iff.mp hτHS).2
    refine isHS_prod_singleton_one (E := Eτ)
      (fun σ hσS ↦ (ZFSet.mem_sep.mp hσS).2) fun g hg σ hσS ↦ ?_
    obtain ⟨hσpow, hσHS⟩ := ZFSet.mem_sep.mp hσS
    obtain ⟨hσsub, hσM⟩ := ZFClass.mem_powersetIn_iff.mp hσpow
    refine ZFSet.mem_sep.mpr ⟨ZFClass.mem_powersetIn_iff.mpr ⟨fun w hw ↦ ?_,
      IsZFModel.actName_mem hZF g hσM⟩, isHS_actName g hσHS⟩
    rcases mem_actName_iff.mp hw with ⟨π, p, hπp, hpP, rfl⟩ | ⟨hwσ, hnot⟩
    · obtain ⟨hπA, _⟩ := ZFSet.pair_mem_prod.mp (hσsub hπp)
      exact ZFSet.pair_mem_prod.mpr
        ⟨mem_dom_actName_of_sym hτHS (isSym_iff.mp hEτ g hg) hπA, actCond_mem_poset g hpP⟩
    · obtain ⟨π, _, p, hpP, rfl⟩ := ZFSet.mem_prod.mp (hσsub hwσ)
      exact (hnot ⟨π, p, rfl, hpP⟩).elim
  let supP : ZFSet.{0} := ZFSet.nameVal G PName
  have hsupPM : supP ∈ symSubmodel n M₀ G :=
    mem_symSubmodel_iff.mpr ⟨PName, hPNameM, hPNameHS, rfl⟩
  let φsub : Language.set.BoundedFormula (symSubmodel n M₀ G) 1 :=
    BoundedFormula.all ((Term.var (.inr 1)).bdMem (Term.var (.inr 0)) ⟹
      (Term.var (.inr 1)).bdMem (Term.var (.inl ⟨ZFSet.nameVal G τ,
        mem_symSubmodel_iff.mpr ⟨τ, hτM, hτHS, rfl⟩⟩)))
  have hsepM := hcompG.sep_boundedFormula_mem hsupPM φsub
  have hEq : (ZFSet.nameVal G τ).powerset.sep (· ∈ symSubmodel n M₀ G) =
      supP.sep (fun z ↦ ∃ hz : z ∈ symSubmodel n M₀ G, φsub.Realize id ![⟨z, hz⟩]) := by
    ext y; simp only [ZFSet.mem_sep, ZFSet.mem_powerset]
    constructor
    · rintro ⟨hyx, hyM⟩
      obtain ⟨ρ, hρM, hρHS, rfl⟩ := mem_symSubmodel_iff.mp hyM
      let Q : ZFSet.{0} → Prop := fun z ↦
        ∃ π r : M₀, z = ZFSet.pair π.1 r.1 ∧ π.1 ∈ A ∧ r.1 ∈ cohenSocksPoset n ∧
          ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n) r.1 π.1 ρ
      have hQDef : M₀.StDef 1 (fun xs ↦ Q (xs 0).1) :=
        StDef.ex (StDef.ex (((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).and
          ((StDef.of_mem_const 1 ⟨A, hAM⟩).and ((StDef.of_mem_const 0 ⟨cohenSocksPoset n, hpM⟩).and
            ((stDef_forcesMem_fixed hZF n ⟨ρ, hρM⟩).relabel ![0, 1])))))
      let σ : ZFSet.{0} := (A.prod (cohenSocksPoset n)).sep Q
      have hσM : σ ∈ M₀ := hQDef.sep_mem htr hZF.satisfiesComprehension (hrud.prod_mem hAM hpM)
      have hσHS : IsHS n σ := by
        rw [isHS_iff, hasFiniteSupport_iff]
        refine ⟨fun z hz ↦ let ⟨_, π, r, hEq, hπA, hrP, _⟩ := ZFSet.mem_sep.mp hz
          ⟨π.1, r.1, hEq, hrP, mem_dom_isHS hτHS hπA⟩, ?_⟩
        obtain ⟨Eτ, hEτ⟩ := hasFiniteSupport_iff.mp (isHS_iff.mp hτHS).2
        obtain ⟨Eρ, hEρ⟩ := hasFiniteSupport_iff.mp (isHS_iff.mp hρHS).2
        refine ⟨Eτ ∪ Eρ, isSym_iff.mpr fun g hg ↦ ZFSet.ext fun z ↦ ?_⟩
        have hstep : ∀ h : GPerm n, actName n h τ = τ → actName n h ρ = ρ → ∀ π r : ZFSet.{0},
            ZFSet.pair π r ∈ σ → ZFSet.pair (actName n h π) (actCond n h r) ∈ σ := by
          intro h hhτ hhρ π r hmem
          obtain ⟨_, π', r', hEq, hπA, hrP, hfm⟩ := ZFSet.mem_sep.mp hmem
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
              ⟨mem_dom_actName_of_sym hτHS hhτ hπA, actCond_mem_poset h hrP⟩,
            actNameM hZF h π', ⟨actCond n h r'.1, htr.mem_of_mem hpM (actCond_mem_poset h hrP)⟩,
            by simp only [coe_actNameM],
            by simpa only [coe_actNameM] using mem_dom_actName_of_sym hτHS hhτ hπA,
            actCond_mem_poset h hrP,
            by simpa only [coe_actNameM, hhρ] using (stFrcsMem_actName h).mp hfm⟩
        rw [fixSubgroup_union, Subgroup.mem_inf] at hg
        constructor
        · intro hz
          rcases mem_actName_iff.mp hz with ⟨π, r, hmem, _, rfl⟩ | ⟨hw, hnot⟩
          · exact hstep g (isSym_iff.mp hEτ g hg.1) (isSym_iff.mp hEρ g hg.2) π r hmem
          · obtain ⟨_, π, r, hEq, _, hrP, _⟩ := ZFSet.mem_sep.mp hw
            exact (hnot ⟨π.1, r.1, hEq, hrP⟩).elim
        · intro hz
          obtain ⟨_, π, r, rfl, _, hrP, _⟩ := ZFSet.mem_sep.mp hz
          exact (pair_mem_actName_iff hrP).mpr (hstep g⁻¹
            (isSym_iff.mp hEτ g⁻¹ (inv_mem hg.1)) (isSym_iff.mp hEρ g⁻¹ (inv_mem hg.2))
            π.1 r.1 hz)
      have hvalσ : ZFSet.nameVal G σ = ZFSet.nameVal G ρ := by
        ext z; rw [ZFSet.mem_nameVal_iff]
        constructor
        · rintro ⟨π, r, hrG, hmem, rfl⟩
          obtain ⟨_, π', r', hEq, _, _, hfm⟩ := ZFSet.mem_sep.mp hmem
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact (ZFClass.forcesMem_truth_iff hZF hP hpM hleM hG π'.2 hρM).mpr ⟨r'.1, hrG, hfm⟩
        · intro hzρ
          obtain ⟨π, s, _, hπs, hπz⟩ := ZFSet.mem_nameVal_iff.mp (hyx hzρ)
          have hπA : π ∈ A := ZFSet.mem_dom_iff.mpr ⟨s, hπs⟩
          have hπM : π ∈ M₀ := htr.mem_of_mem hAM hπA
          obtain ⟨r, hrG, hfm⟩ :=
            (ZFClass.forcesMem_truth_iff hZF hP hpM hleM hG hπM hρM).mp (hπz.symm ▸ hzρ)
          have hrP := hG.1 r hrG
          refine ⟨π, r, hrG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπA, hrP⟩,
            ⟨π, hπM⟩, ⟨r, htr.mem_of_mem hpM hrP⟩, rfl, hπA, hrP, hfm⟩, hπz⟩
      have hσS : σ ∈ S :=
        ZFSet.mem_sep.mpr ⟨ZFClass.mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hσM⟩, hσHS⟩
      have hySup : ZFSet.nameVal G ρ ∈ supP := ZFSet.mem_nameVal_iff.mpr
        ⟨σ, cohenSocksOne, hG.2.1, ZFSet.pair_mem_prod.mpr ⟨hσS, ZFSet.mem_singleton.mpr rfl⟩,
          hvalσ⟩
      refine ⟨hySup, hyM, ?_⟩
      simp only [φsub, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        Term.realize_bdMem, ZFClass.relMap_memSymb, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
        Matrix.cons_val_zero]
      exact fun w hw ↦ hyx hw
    · rintro ⟨_, hyG, hφ⟩
      simp only [φsub, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        Term.realize_bdMem, ZFClass.relMap_memSymb, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
        Matrix.cons_val_zero] at hφ
      exact ⟨fun w hw ↦ hφ ⟨w, htrG.mem_of_mem hyG hw⟩ hw, hyG⟩
  exact hEq ▸ hsepM

/-! ### 4. Rudimentary Closure in `symSubmodel n M₀ G` -/

/-- `symSubmodel n M₀ G` is rudimentarily closed. -/
theorem symSubmodel_isRudimentaryClosed {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    (symSubmodel n M₀ G).IsRudimentaryClosed := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hpM := cohenSocksPoset_mem hZF n; have hleM := cohenSocksLe_mem hZF n
  have htrG := symSubmodel_isTransitiveClass (n := n) htr G
  have hcompG := symSubmodel_satisfiesComprehension hZF hG
  have hpowG := symSubmodel_satisfiesPowerset hZF hG
  have hupairG : ∀ ⦃x y : ZFSet.{0}⦄,
      x ∈ symSubmodel n M₀ G → y ∈ symSubmodel n M₀ G →
        ({x, y} : ZFSet.{0}) ∈ symSubmodel n M₀ G := by
    rintro x y hx hy
    obtain ⟨σ, hσM, hσHS, rfl⟩ := mem_symSubmodel_iff.mp hx
    obtain ⟨τ, hτM, hτHS, rfl⟩ := mem_symSubmodel_iff.mp hy
    exact mem_symSubmodel_iff.mpr ⟨ZFSet.upairName cohenSocksOne σ τ,
      hrud.upair_mem (hrud.pair_mem hσM (cohenSocksOne_mem hZF))
        (hrud.pair_mem hτM (cohenSocksOne_mem hZF)),
      isHS_upairName hσHS hτHS, ZFSet.nameVal_upairName hG.2.1⟩
  have hsUnionG : ∀ ⦃x : ZFSet.{0}⦄,
      x ∈ symSubmodel n M₀ G → x.sUnion ∈ symSubmodel n M₀ G := by
    rintro x hx
    obtain ⟨τ, hτM, hτHS, rfl⟩ := mem_symSubmodel_iff.mp hx
    let tc : ZFSet.{0} := τ.transitiveClosure
    have htcM : tc ∈ M₀ := hZF.stTransitiveClsre_mem hτM
    have htcTr : tc.IsTransitive := ZFSet.isTransitive_transitiveClosure τ
    let Q : ZFSet.{0} → Prop := fun z ↦
      ∃ π r σ s u : M₀, z = ZFSet.pair π.1 r.1 ∧ ZFSet.pair σ.1 s.1 ∈ τ ∧
        ZFSet.pair π.1 u.1 ∈ σ.1 ∧ r.1 ∈ cohenSocksPoset n ∧ s.1 ∈ cohenSocksPoset n ∧
        u.1 ∈ cohenSocksPoset n ∧ ZFSet.pair r.1 s.1 ∈ cohenSocksLe n ∧
        ZFSet.pair r.1 u.1 ∈ cohenSocksLe n
    have hQDef : M₀.StDef 1 (fun xs ↦ Q (xs 0).1) :=
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (
        ((ZFClass.isDef_isPair htr).relabel ![4, 3, 5]).and <|
        (ZFClass.stDef_pairMem_const htr ⟨τ, hτM⟩ 2 1).and <|
        ((ZFClass.isDef_pairMem htr).relabel ![4, 0, 2]).and <|
        (StDef.of_mem_const 3 ⟨cohenSocksPoset n, hpM⟩).and <|
        (StDef.of_mem_const 1 ⟨cohenSocksPoset n, hpM⟩).and <|
        (StDef.of_mem_const 0 ⟨cohenSocksPoset n, hpM⟩).and <|
        (ZFClass.stDef_pairMem_const htr ⟨cohenSocksLe n, hleM⟩ 3 1).and
        (ZFClass.stDef_pairMem_const htr ⟨cohenSocksLe n, hleM⟩ 3 0))))))
    let suName : ZFSet.{0} := (tc.prod (cohenSocksPoset n)).sep Q
    have hsuNameM : suName ∈ M₀ :=
      hQDef.sep_mem htr hZF.satisfiesComprehension (hrud.prod_mem htcM hpM)
    have hsuNameHS : IsHS n suName := by
      rw [isHS_iff, hasFiniteSupport_iff]
      refine ⟨fun z hz ↦ ?_, ?_⟩
      · obtain ⟨_, π, r, σ, s, u, hEq, hσs, hπu, hrP, _⟩ := ZFSet.mem_sep.mp hz
        obtain ⟨σ', _, hEqσ, _, hσHS⟩ := (isHS_iff.mp hτHS).1 (ZFSet.pair σ.1 s.1) hσs
        rw [← (ZFSet.pair_injective hEqσ).1] at hσHS
        obtain ⟨π', _, hEqπ, _, hπHS⟩ := (isHS_iff.mp hσHS).1 (ZFSet.pair π.1 u.1) hπu
        exact ⟨π.1, r.1, hEq, hrP, (ZFSet.pair_injective hEqπ).1 ▸ hπHS⟩
      · obtain ⟨Eτ, hEτ⟩ := hasFiniteSupport_iff.mp (isHS_iff.mp hτHS).2
        refine ⟨Eτ, isSym_iff.mpr fun g hg ↦ ZFSet.ext fun z ↦ ?_⟩
        have hstep : ∀ h : GPerm n, actName n h τ = τ → ∀ π r : ZFSet.{0},
            ZFSet.pair π r ∈ suName →
            ZFSet.pair (actName n h π) (actCond n h r) ∈ suName := by
          intro h hhτ π r hmem
          obtain ⟨_, π', r', σ, s, u, hEq, hσs, hπu, hrP, hsP, huP, hrs, hru⟩ :=
            ZFSet.mem_sep.mp hmem
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          have hσ's' : ZFSet.pair (actName n h σ.1) (actCond n h s.1) ∈ τ :=
            hhτ ▸ (pair_mem_actName_iff (actCond_mem_poset h hsP)).mpr
              (by simpa only [actName_inv_cancel, actCond_inv_cancel] using hσs)
          have hπ'u' : ZFSet.pair (actName n h π'.1) (actCond n h u.1) ∈ actName n h σ.1 :=
            mem_actName_iff.mpr (.inl ⟨π'.1, u.1, hπu, huP, rfl⟩)
          have hσ'tc : actName n h σ.1 ∈ tc :=
            htcTr.mem_trans (ZFSet.mem_singleton.mpr rfl) <|
              htcTr.mem_trans (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
                (ZFSet.mem_transitiveClosure_of_mem hσ's')
          have hπ'tc : actName n h π'.1 ∈ tc :=
            htcTr.mem_trans (ZFSet.mem_singleton.mpr rfl) <|
              htcTr.mem_trans (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
                (htcTr.mem_trans hπ'u' hσ'tc)
          have hr'P := actCond_mem_poset h hrP
          have hs'P := actCond_mem_poset h hsP; have hu'P := actCond_mem_poset h huP
          exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπ'tc, hr'P⟩,
            ⟨_, htr.mem_of_mem htcM hπ'tc⟩, ⟨_, htr.mem_of_mem hpM hr'P⟩,
            ⟨_, htr.mem_of_mem htcM hσ'tc⟩, ⟨_, htr.mem_of_mem hpM hs'P⟩,
            ⟨_, htr.mem_of_mem hpM hu'P⟩, rfl, hσ's', hπ'u', hr'P, hs'P, hu'P,
            pair_mem_cohenSocksLe_actCond_iff.mpr hrs,
            pair_mem_cohenSocksLe_actCond_iff.mpr hru⟩
        constructor
        · intro hz
          rcases mem_actName_iff.mp hz with ⟨π, r, hmem, _, rfl⟩ | ⟨hw, hnot⟩
          · exact hstep g (isSym_iff.mp hEτ g hg) π r hmem
          · obtain ⟨_, π, r, _, _, _, hEq, _, _, hrP, _⟩ := ZFSet.mem_sep.mp hw
            exact (hnot ⟨π.1, r.1, hEq, hrP⟩).elim
        · intro hz
          obtain ⟨_, π, r, _, _, _, rfl, _, _, hrP, _⟩ := ZFSet.mem_sep.mp hz
          exact (pair_mem_actName_iff hrP).mpr
            (hstep g⁻¹ (isSym_iff.mp hEτ g⁻¹ (inv_mem hg)) π.1 r.1 hz)
    refine mem_symSubmodel_iff.mpr ⟨suName, hsuNameM, hsuNameHS, ZFSet.ext fun z ↦ ?_⟩
    rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨π, r, hrG, hmem, rfl⟩
      obtain ⟨_, π', r', σ, s, u, hEq, hσs, hπu, _, hsP, huP, hrs, hru⟩ := ZFSet.mem_sep.mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨ZFSet.nameVal G σ.1,
        ZFSet.mem_nameVal_iff.mpr ⟨σ.1, s.1, hG.2.2.1 r'.1 hrG s.1 hsP hrs, hσs, rfl⟩,
        ZFSet.mem_nameVal_iff.mpr ⟨π'.1, u.1, hG.2.2.1 r'.1 hrG u.1 huP hru, hπu, rfl⟩⟩
    · rintro ⟨y, hyx, hzy⟩
      obtain ⟨σ, s, hsG, hσs, rfl⟩ := ZFSet.mem_nameVal_iff.mp hyx
      obtain ⟨π, u, huG, hπu, rfl⟩ := ZFSet.mem_nameVal_iff.mp hzy
      obtain ⟨r, hrG, hrs, hru⟩ := hG.2.2.2.1 s hsG u huG
      have hσtc : σ ∈ tc :=
        htcTr.mem_trans (ZFSet.mem_singleton.mpr rfl) <|
          htcTr.mem_trans (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
            (ZFSet.mem_transitiveClosure_of_mem hσs)
      have hπtc : π ∈ tc :=
        htcTr.mem_trans (ZFSet.mem_singleton.mpr rfl) <|
          htcTr.mem_trans (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
            (htcTr.mem_trans hπu hσtc)
      have hrP := hG.1 r hrG; have hsP := hG.1 s hsG; have huP := hG.1 u huG
      refine ⟨π, r, hrG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπtc, hrP⟩,
        ⟨π, htr.mem_of_mem htcM hπtc⟩, ⟨r, htr.mem_of_mem hpM hrP⟩,
        ⟨σ, htr.mem_of_mem htcM hσtc⟩, ⟨s, htr.mem_of_mem hpM hsP⟩,
        ⟨u, htr.mem_of_mem hpM huP⟩, rfl, hσs, hπu, hrP, hsP, huP, hrs, hru⟩, rfl⟩
  have hsdiffG : ∀ ⦃x y : ZFSet.{0}⦄,
      x ∈ symSubmodel n M₀ G → y ∈ symSubmodel n M₀ G → x \ y ∈ symSubmodel n M₀ G := by
    intro x y hxM hyM
    let φ : Language.set.BoundedFormula (symSubmodel n M₀ G) 1 :=
      ∼((Term.var (.inr 0)).bdMem (Term.var (.inl ⟨y, hyM⟩)))
    have hEq : x \ y = x.sep (fun z ↦ ∃ hz : z ∈ symSubmodel n M₀ G,
        φ.Realize id ![⟨z, hz⟩]) := by
      ext z; simp only [ZFSet.mem_sdiff, ZFSet.mem_sep, φ, BoundedFormula.realize_not,
        Term.realize_bdMem, ZFClass.relMap_memSymb, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
        Matrix.cons_val_zero]
      exact ⟨fun ⟨hzx, hzy⟩ ↦ ⟨hzx, htrG.mem_of_mem hxM hzx, hzy⟩, fun ⟨hzx, _, hzy⟩ ↦ ⟨hzx, hzy⟩⟩
    exact hEq ▸ hcompG.sep_boundedFormula_mem hxM φ
  have hprodG : ∀ ⦃x y : ZFSet.{0}⦄,
      x ∈ symSubmodel n M₀ G → y ∈ symSubmodel n M₀ G → x.prod y ∈ symSubmodel n M₀ G := by
    intro x y hxM hyM
    have hunionM : x ∪ y ∈ symSubmodel n M₀ G := by
      rw [← ZFSet.sUnion_pair]; exact hsUnionG (hupairG hxM hyM)
    let P1 : ZFSet.{0} := (x ∪ y).powerset.sep (· ∈ symSubmodel n M₀ G)
    let P2 : ZFSet.{0} := P1.powerset.sep (· ∈ symSubmodel n M₀ G)
    have hP2M : P2 ∈ symSubmodel n M₀ G := hpowG P1 (hpowG (x ∪ y) hunionM)
    have hDefProd : (symSubmodel n M₀ G).StDef 1 (fun xs ↦ ∃ a b : symSubmodel n M₀ G,
        a.1 ∈ x ∧ b.1 ∈ y ∧ (xs 0).1 = ZFSet.pair a.1 b.1) :=
      StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨x, hxM⟩).and ((StDef.of_mem_const 0 ⟨y, hyM⟩).and
        ((ZFClass.isDef_isPair htrG).relabel ![1, 0, 2]))))
    have hEq : x.prod y = P2.sep (fun z ↦
        ∃ a b : symSubmodel n M₀ G, a.1 ∈ x ∧ b.1 ∈ y ∧ z = ZFSet.pair a.1 b.1) := by
      ext z; rw [ZFSet.mem_prod, ZFSet.mem_sep]; constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        have haG := htrG.mem_of_mem hxM ha; have hbG := htrG.mem_of_mem hyM hb
        have hsaG : ({a} : ZFSet.{0}) ∈ symSubmodel n M₀ G :=
          (show ({a, a} : ZFSet.{0}) = {a} from by ext w; simp) ▸ hupairG haG haG
        have habG : ({a, b} : ZFSet.{0}) ∈ symSubmodel n M₀ G := hupairG haG hbG
        have hsaP1 : ({a} : ZFSet.{0}) ∈ P1 := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ hw ↦
          ZFSet.mem_union.mpr (.inl ((ZFSet.mem_singleton.mp hw) ▸ ha)), hsaG⟩
        have habP1 : ({a, b} : ZFSet.{0}) ∈ P1 :=
          ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ hw ↦
          (ZFSet.mem_insert_iff.mp hw).elim (fun e ↦ ZFSet.mem_union.mpr (.inl (e ▸ ha)))
            (fun hw ↦ ZFSet.mem_union.mpr (.inr ((ZFSet.mem_singleton.mp hw) ▸ hb))), habG⟩
        have hpP2 : ZFSet.pair a b ∈ P2 := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ hw ↦ (by
          rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
          exact hw.elim (· ▸ hsaP1) (· ▸ habP1)), by rw [ZFSet.pair]; exact hupairG hsaG habG⟩
        exact ⟨hpP2, ⟨a, haG⟩, ⟨b, hbG⟩, ha, hb, rfl⟩
      · rintro ⟨_, a, b, ha, hb, rfl⟩; exact ⟨a.1, ha, b.1, hb, rfl⟩
    exact hEq ▸ hDefProd.sep_mem (P := fun z ↦ ∃ a b : symSubmodel n M₀ G,
      a.1 ∈ x ∧ b.1 ∈ y ∧ z = ZFSet.pair a.1 b.1) htrG hcompG hP2M
  exact ⟨checkName_mem_symSubmodel hZF hG hrud.empty_mem,
    omega_mem_symSubmodel hZF hG, hupairG, hsUnionG, hsdiffG, hprodG⟩

/-! ### 5. Replacement in `symSubmodel n M₀ G` and Main Model Theorems -/

/-- Relativized Replacement holds in `symSubmodel n M₀ G`. -/
theorem symSubmodel_satisfiesReplacement {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    (symSubmodel n M₀ G).SatisfiesReplacement := by
  classical
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hP := isZFForcingPoset_cohenSocks n; have hpM := cohenSocksPoset_mem hZF n
  have htrG := symSubmodel_isTransitiveClass (n := n) htr G
  have hcompG := symSubmodel_satisfiesComprehension hZF hG
  rw [ZFClass.satisfiesReplacement_iff_boundedFormula]
  intro x hxM ψ huniq
  obtain ⟨τ, hτM, hτHS, rfl⟩ := mem_symSubmodel_iff.mp hxM
  obtain ⟨k, p, ψ₀, hψ₀⟩ := boundedFormula_factor_params ψ
  have hτsEx : ∀ i : Fin k, ∃ η : M₀, IsHS n η.1 ∧ ZFSet.nameVal G η.1 = (p i).1 := fun i ↦
    let ⟨η, hηM, hηHS, hηval⟩ := mem_symSubmodel_iff.mp (p i).2; ⟨⟨η, hηM⟩, hηHS, hηval⟩
  let τs : Fin k → M₀ := fun i ↦ (hτsEx i).choose
  have hτsHS : ∀ i : Fin k, IsHS n (τs i).1 := fun i ↦ (hτsEx i).choose_spec.1
  have hτsVal : ∀ i : Fin k, ZFSet.nameVal G (τs i).1 = (p i).1 :=
    fun i ↦ (hτsEx i).choose_spec.2
  have hdomM : τ.dom ∈ M₀ := hZF.stDmMem hτM
  have hFDef := stDef_forcesHS_snoc2 hZF n ψ₀ τs
  let Rel : M₀ → M₀ → Prop := fun z η ↦
    IsHS n η.1 ∧ ∃ π q : M₀, z.1 = ZFSet.pair π.1 q.1 ∧
      ForcesHS n M₀ Empty.elim ψ₀ q.1 (Fin.snoc (Fin.snoc τs π) η)
  have hRelDef : M₀.StDef 2 (fun xs ↦ Rel (xs 0) (xs 1)) :=
    ((isDef_isHS hZF n).relabel ![1]).and
      (StDef.ex (StDef.ex (((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).and
        (hFDef.relabel ![0, 1, 3]))))
  let A : ZFSet.{0} := (τ.dom.prod (cohenSocksPoset n)).sep
    (fun z ↦ ∃ hz : z ∈ M₀, ∃ η : M₀, Rel ⟨z, hz⟩ η)
  have hADef : M₀.StDef 1 (fun xs ↦ ∃ η : M₀, Rel (xs 0) η) := StDef.ex (hRelDef.relabel ![1, 0])
  have hAM : A ∈ M₀ := by
    have hEq : A = (τ.dom.prod (cohenSocksPoset n)).sep (fun z ↦
        ∃ η : M₀, IsHS n η.1 ∧ ∃ π q : M₀, z = ZFSet.pair π.1 q.1 ∧
          ForcesHS n M₀ Empty.elim ψ₀ q.1 (Fin.snoc (Fin.snoc τs π) η)) := by
      ext z; simp only [A, ZFSet.mem_sep]
      exact and_congr_right fun hz ↦ ⟨fun ⟨_, η, h⟩ ↦ ⟨η, h⟩,
        fun ⟨η, h⟩ ↦ ⟨htr.mem_of_mem (hrud.prod_mem hdomM hpM) hz, η, h⟩⟩
    exact hEq ▸ hADef.sep_mem htr hZF.satisfiesComprehension (hrud.prod_mem hdomM hpM)
  obtain ⟨B, hBM, hB⟩ := hZF.collection hAM hRelDef fun z hz ↦
    let ⟨_, _, η, h⟩ := ZFSet.mem_sep.mp hz; ⟨η, h⟩
  let B' : ZFSet.{0} := B.sep (IsHS n)
  have hB'M : B' ∈ M₀ := (isDef_isHS hZF n).sep_mem htr hZF.satisfiesComprehension hBM
  let gB'M : (gPermSet n).prod B' ∈ M₀ := hrud.prod_mem (gPermSet_mem hZF n) hB'M
  let Orb : M₀ → M₀ → Prop := fun w η' ↦
    ∃ gZF η : M₀, w.1 = ZFSet.pair gZF.1 η.1 ∧ IsGPermZF n gZF.1 ∧
      ∃ g : GPerm n, gPermToZF n g = gZF.1 ∧ η'.1 = actName n g η.1
  have hOrbDef : M₀.StDef 2 (fun xs ↦ Orb (xs 0) (xs 1)) :=
    StDef.ex (StDef.ex (((ZFClass.isDef_isPair htr).relabel ![1, 0, 2]).and
      ((isDef_actName hZF n).relabel ![1, 0, 3])))
  have hOrbUniq : ∀ w : M₀, w.1 ∈ (gPermSet n).prod B' → ∃! η' : M₀, Orb w η' := by
    intro w hw; obtain ⟨gZF, hgZF, η, hηB', hwEq⟩ := ZFSet.mem_prod.mp hw
    have hgZF' : IsGPermZF n gZF := mem_gPermSet_iff.mp hgZF
    obtain ⟨g, hg⟩ := exists_gPerm_of_isGPermZF hgZF'
    have hgZFM := htr.mem_of_mem (gPermSet_mem hZF n) hgZF
    have hηM := htr.mem_of_mem hB'M hηB'
    refine ⟨⟨actName n g η, IsZFModel.actName_mem hZF g hηM⟩,
      ⟨⟨gZF, hgZFM⟩, ⟨η, hηM⟩, hwEq, hgZF', g, hg, rfl⟩,
      fun η'' ⟨gZF₁, η₁, hw1, _, g₁, hg₁, hact1⟩ ↦ Subtype.ext ?_⟩
    obtain ⟨eg, eη⟩ := ZFSet.pair_injective (hwEq.symm.trans hw1)
    have hg₁eq : g₁ = g := gPermToZF_injective n (hg₁.trans (eg.symm.trans hg.symm))
    exact hact1.trans (by dsimp only; rw [hg₁eq, eη])
  obtain ⟨R, hRM, hR⟩ := hOrbDef.replacement hZF.satisfiesReplacement gB'M hOrbUniq
  have hR_iff : ∀ z : ZFSet.{0}, z ∈ R ↔
      ∃ g : GPerm n, ∃ η ∈ B, IsHS n η ∧ z = actName n g η := fun z ↦ by
    rw [hR]; constructor
    · rintro ⟨_, w, hw, gZF, η, hwEq, _, g, _, hzEq⟩
      obtain ⟨_, _, η₀, hη₀B', hwEq'⟩ := ZFSet.mem_prod.mp hw
      obtain ⟨_, hηeq⟩ := ZFSet.pair_injective (hwEq.symm.trans hwEq')
      obtain ⟨hη₀B, hη₀HS⟩ := ZFSet.mem_sep.mp hη₀B'
      exact ⟨g, η₀, hη₀B, hη₀HS, hzEq.trans (congrArg (actName n g) hηeq)⟩
    · rintro ⟨g, η, hηB, hηHS, rfl⟩
      have hηB' : η ∈ B' := ZFSet.mem_sep.mpr ⟨hηB, hηHS⟩
      have hgMem : gPermToZF n g ∈ gPermSet n := mem_gPermSet_iff.mpr (isGPermZF_gPermToZF n g)
      have hgM := htr.mem_of_mem (gPermSet_mem hZF n) hgMem
      have hηM := htr.mem_of_mem hB'M hηB'
      exact ⟨IsZFModel.actName_mem hZF g hηM, ⟨_, hrud.pair_mem hgM hηM⟩,
        ZFSet.pair_mem_prod.mpr ⟨hgMem, hηB'⟩, ⟨_, hgM⟩, ⟨_, hηM⟩, rfl,
        isGPermZF_gPermToZF n g, g, rfl, rfl⟩
  let YName : ZFSet.{0} := R.prod {cohenSocksOne}
  have hYNameM : YName ∈ M₀ := hrud.prod_mem hRM (hrud.singleton_mem (cohenSocksOne_mem hZF))
  have hYNameHS : IsHS n YName := isHS_prod_singleton_one (E := ∅)
    (fun η hηR ↦ let ⟨h, _, _, hη₀HS, hEq⟩ := (hR_iff η).mp hηR; hEq ▸ isHS_actName h hη₀HS)
    fun g _ η hηR ↦ let ⟨h, η₀, hη₀B, hη₀HS, hEq⟩ := (hR_iff η).mp hηR
      (hR_iff _).mpr ⟨g * h, η₀, hη₀B, hη₀HS, hEq ▸ (actName_mul n g h η₀).symm⟩
  let supY : ZFSet.{0} := ZFSet.nameVal G YName
  have hsupYM : supY ∈ symSubmodel n M₀ G :=
    mem_symSubmodel_iff.mpr ⟨YName, hYNameM, hYNameHS, rfl⟩
  have hψDef : (symSubmodel n M₀ G).StDef 2 (fun xs ↦ ψ.Realize id xs) :=
    ⟨ψ.toFormula, fun xs ↦ by
      rw [BoundedFormula.realize_toFormula]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]⟩
  have hImgDef : (symSubmodel n M₀ G).StDef 1 (fun xs ↦
      ∃ hz : (xs 0).1 ∈ symSubmodel n M₀ G,
        ∃ a : symSubmodel n M₀ G, a.1 ∈ ZFSet.nameVal G τ ∧
          ψ.Realize id ![a, ⟨(xs 0).1, hz⟩]) :=
    (StDef.ex ((StDef.of_mem_const (M := symSubmodel n M₀ G) 0
      ⟨ZFSet.nameVal G τ, mem_symSubmodel_iff.mpr ⟨τ, hτM, hτHS, rfl⟩⟩).and
        (hψDef.relabel ![0, 1]))).congr fun xs ↦
      ⟨fun ⟨_, a, ha, hψ⟩ ↦ ⟨a, ha, by convert hψ using 2; funext i; fin_cases i <;> rfl⟩,
       fun ⟨a, ha, hψ⟩ ↦ ⟨(xs 0).2, a, ha, by convert hψ using 2; funext i; fin_cases i <;> rfl⟩⟩
  have hImgM := hImgDef.sep_mem
    (P := fun z ↦ ∃ hz : z ∈ symSubmodel n M₀ G,
      ∃ a : symSubmodel n M₀ G, a.1 ∈ ZFSet.nameVal G τ ∧ ψ.Realize id ![a, ⟨z, hz⟩])
    htrG hcompG hsupYM
  refine ⟨_, hImgM, fun z ↦ ?_⟩
  rw [ZFSet.mem_sep]; constructor
  · exact And.right
  · rintro ⟨hzG, a, ha, hψ⟩
    obtain ⟨π, s, _, hπs, hπa⟩ := ZFSet.mem_nameVal_iff.mp ha
    have hπdom : π ∈ τ.dom := ZFSet.mem_dom_iff.mpr ⟨s, hπs⟩
    have hπM : π ∈ M₀ := htr.mem_of_mem hdomM hπdom
    have hπHS : IsHS n π := mem_dom_isHS hτHS hπdom
    obtain ⟨η₀, hη₀M, hη₀HS, hη₀z⟩ := mem_symSubmodel_iff.mp hzG
    let zS : ↥(symSubmodel n M₀ G) := ⟨z, hzG⟩
    let pS : Fin (k + 2) → ↥(symSubmodel n M₀ G) := Fin.snoc (Fin.snoc p a) zS
    have hsnocHS₀ : ∀ i : Fin (k + 2), IsHS n
        ((Fin.snoc (Fin.snoc τs (⟨π, hπM⟩ : M₀)) (⟨η₀, hη₀M⟩ : M₀) : Fin (k + 2) → M₀) i).1 :=
      Fin.lastCases (by simpa only [Fin.snoc_last] using hη₀HS)
        (Fin.lastCases (by simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hπHS)
          (fun j ↦ by simpa only [Fin.snoc_castSucc] using hτsHS j))
    have hsnocVal₀ : ∀ i : Fin (k + 2),
        ZFSet.nameVal G
          ((Fin.snoc (Fin.snoc τs (⟨π, hπM⟩ : M₀)) (⟨η₀, hη₀M⟩ : M₀) : Fin (k + 2) → M₀) i).1 =
          (pS i).1 :=
      Fin.lastCases (by simpa only [pS, Fin.snoc_last] using hη₀z)
        (Fin.lastCases (by simpa only [pS, Fin.snoc_castSucc, Fin.snoc_last] using hπa)
          (fun j ↦ by simpa only [pS, Fin.snoc_castSucc] using hτsVal j))
    have hψ₀R : ψ₀.Realize Empty.elim pS := by
      dsimp only [pS]; rw [← fin_append_snoc2]; exact (hψ₀ id ![a, zS]).mpr hψ
    obtain ⟨q, hqG, hF⟩ :=
      (forcesHS_truth_iff_of_val hZF hG ψ₀ (v := Empty.elim) (fun e ↦ e.elim) (vG := Empty.elim)
        (fun e ↦ e.elim) hsnocHS₀ hsnocVal₀).mp hψ₀R
    have hqP := hG.1 q hqG; have hqMem := htr.mem_of_mem hpM hqP
    have hpairM := hrud.pair_mem hπM hqMem
    have hpairA : ZFSet.pair π q ∈ A :=
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπdom, hqP⟩,
        hpairM, ⟨η₀, hη₀M⟩, hη₀HS, ⟨π, hπM⟩, ⟨q, hqMem⟩, rfl, hF⟩
    obtain ⟨η, hηB, hηHS, π', q', hEq, hF'⟩ := hB ⟨ZFSet.pair π q, hpairM⟩ hpairA
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hηG : ZFSet.nameVal G η.1 ∈ symSubmodel n M₀ G :=
      mem_symSubmodel_iff.mpr ⟨η.1, η.2, hηHS, rfl⟩
    let yS : ↥(symSubmodel n M₀ G) := ⟨ZFSet.nameVal G η.1, hηG⟩
    let pS' : Fin (k + 2) → ↥(symSubmodel n M₀ G) := Fin.snoc (Fin.snoc p a) yS
    have hsnocHS' : ∀ i : Fin (k + 2),
        IsHS n ((Fin.snoc (Fin.snoc τs π') η : Fin (k + 2) → M₀) i).1 :=
      Fin.lastCases (by simpa only [Fin.snoc_last] using hηHS)
        (Fin.lastCases (by simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hπHS)
          (fun j ↦ by simpa only [Fin.snoc_castSucc] using hτsHS j))
    have hsnocVal' : ∀ i : Fin (k + 2),
        ZFSet.nameVal G ((Fin.snoc (Fin.snoc τs π') η : Fin (k + 2) → M₀) i).1 = (pS' i).1 :=
      Fin.lastCases (by simp [pS', yS])
        (Fin.lastCases (by simpa only [pS', Fin.snoc_castSucc, Fin.snoc_last] using hπa)
          (fun j ↦ by simpa only [pS', Fin.snoc_castSucc] using hτsVal j))
    have hψ' : ψ.Realize id ![a, yS] := by
      rw [← (hψ₀ id ![a, yS]), fin_append_snoc2]
      exact (forcesHS_truth_iff_of_val hZF hG ψ₀ (v := Empty.elim) (fun e ↦ e.elim)
        (vG := Empty.elim) (fun e ↦ e.elim) hsnocHS' hsnocVal').mpr ⟨q'.1, hqG, hF'⟩
    have hzEq : ZFSet.nameVal G η.1 = z := congrArg Subtype.val ((huniq a ha).unique hψ' hψ)
    have hηR : η.1 ∈ R := (hR_iff η.1).mpr ⟨1, η.1, hηB, hηHS, (actName_one n η.1).symm⟩
    have hzSup : z ∈ supY := ZFSet.mem_nameVal_iff.mpr ⟨η.1, cohenSocksOne, hG.2.1,
      ZFSet.pair_mem_prod.mpr ⟨hηR, ZFSet.mem_singleton.mpr rfl⟩, hzEq⟩
    exact ⟨hzSup, hzG, a, ha, hψ⟩

/-- For any transitive `ZF`-model class `M₀` and `M₀`-generic filter `G` on `cohenSocksPoset n`,
the symmetric submodel `symSubmodel n M₀ G` is a transitive `ZF`-model class. -/
theorem symSubmodel_isZFModel {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    (symSubmodel n M₀ G).IsZFModel :=
  ⟨symSubmodel_isTransitiveClass hZF.isTransitiveClass G,
   symSubmodel_isRudimentaryClosed hZF hG,
   symSubmodel_satisfiesPowerset hZF hG,
   symSubmodel_satisfiesComprehension hZF hG,
   symSubmodel_satisfiesReplacement hZF hG⟩

/-- For any transitive `ZF`-model class `M₀` and `M₀`-generic filter `G` on `cohenSocksPoset n`,
the class substructure of `symSubmodel n M₀ G` models `zfTheory`. -/
theorem symSubmodel_models_zfTheory {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    {G : Set ZFSet.{0}}
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G) :
    ZFSet.classSubstructure (symSubmodel n M₀ G : Set ZFSet.{0}) ⊨ zfTheory :=
  zfClass_models_zfTheory_of_isZFModel (symSubmodel_isZFModel hZF hG)

end Papers.arxiv_2309_11634
