import Sorting.NineTraceStatements
theorem Sorting.low_9_by_trace (hs : Sorting.low9_trace_sound.Statement)
    (he : Sorting.low9_trace_exists.Statement) : Sorting.low_9.Statement := by
  obtain ⟨t,rows,width,bound⟩ := he
  exact hs t rows width bound
