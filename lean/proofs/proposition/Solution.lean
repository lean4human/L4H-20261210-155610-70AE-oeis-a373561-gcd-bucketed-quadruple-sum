-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S3.Factorization.A373561

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, a373561Summand, D5.S3.Factorization.A373561.f] using
    D5.S3.Factorization.A373561.a373561
