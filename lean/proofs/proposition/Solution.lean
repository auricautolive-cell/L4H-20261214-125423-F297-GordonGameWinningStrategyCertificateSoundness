import Target

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n advance strategy fuel
  induction fuel with
  | zero =>
    intro winnerToMove current visited used cert evaluationDepth _
    change winnerToMove = false ∧ ∀ step, ¬ gordonLegal advance current visited used step at cert
    obtain ⟨rfl, terminal⟩ := cert
    cases evaluationDepth with
    | zero => simp [gordonWins]
    | succ depth =>
      rw [gordonWins]
      simp only [Bool.false_eq_true, iff_false]
      rintro ⟨step, legal, _⟩
      exact terminal step legal
  | succ fuel ih =>
    intro winnerToMove current visited used cert evaluationDepth depthBound
    cases evaluationDepth with
    | zero => omega
    | succ evaluationDepth =>
      have depthBound' : fuel ≤ evaluationDepth := by omega
      rw [gordonWins]
      cases winnerToMove with
      | false =>
        simp only [gordonCertificate] at cert
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨step, legal, replyLoses⟩
        have replyWins := ih true _ _ _ (cert step legal) evaluationDepth depthBound'
        exact replyLoses (replyWins.mpr rfl)
      | true =>
        simp only [gordonCertificate] at cert
        simp only [iff_true]
        obtain ⟨legal, replyCert⟩ := cert
        refine ⟨strategy (fuel + 1) current visited used, legal, ?_⟩
        intro replyWins
        exact Bool.false_ne_true ((ih false _ _ _ replyCert evaluationDepth depthBound').mp replyWins)
