import OMAStatements.S_arxiv_2308_04015

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_04015.main) := by
  intro h
  have he : OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1) = 1 := by
    simp [OMA.S_arxiv_2308_04015.edgeCount]
  have hc : OMA.S_arxiv_2308_04015.allCycleLengths
      (1 : Equiv.Perm (Fin (OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1)))) =
      OMA.S_arxiv_2308_04015.faceLengths (fun _ : Fin 1 => 1) := by
    simp [OMA.S_arxiv_2308_04015.allCycleLengths, OMA.S_arxiv_2308_04015.faceLengths, he]
  have hr := (h 1 1 (fun _ => 1) le_rfl (fun _ => le_rfl) 1 hc).1
  have h0 : OMA.S_arxiv_2308_04015.hurwitz 1 (fun _ : Fin 1 => 1) 1 = 0 := by
    unfold OMA.S_arxiv_2308_04015.hurwitz
    simp only []
    classical
    rw [Finset.filter_false_of_mem]
    · simp
    · intro ab _ hab
      have hi := hab.1 ⟨0, by omega⟩
      have h1 := (ab ⟨0, by omega⟩).1.isLt
      have h2 := (ab ⟨0, by omega⟩).2.isLt
      rw [Fin.lt_def] at hi
      omega
  rw [h0] at hr
  have := hr Complex.I (by simp)
  simp at this
