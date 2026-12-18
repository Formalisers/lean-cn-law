import CnLaw.Syntax.Article
import CnLaw.Syntax.EditionRegistry
import CnLaw.Kernel.Organization

/-! Executable example for the author guide. The rule and sources are synthetic. -/
namespace CnLaw.AuthorRelationExample

open CnLaw.Organization

edition_family for registered "fixture-author-relation" titled "作者建模示例" where
  enacted ("2020-01-01", 20200101)

formalized_article exampleArticle retained_from .enacted2020 where
  | S acceptApplication source 1 "1"
    | VERB
      | S
        | NOUN "凭证"
        | ADJ "齐备"
        | CCONJ "且"
        | ADP "在"
        | NOUN "有效期"
        | NOUN "内"
      | PUNCT "，"
      | VERB
        | VERB "受理"
        | NOUN "申请"
      , { description := "把齐备和在有效期内都作为受理条件。"
          formalization := fun node =>
            model_phrase root_field conditions : (FactStatus → FactStatus → FactStatus) :=
              FactStatus.and => node }
    | PUNCT "。"

#guard acceptApplication.model.quotation == "凭证齐备且在有效期内，受理申请。"
#guard acceptApplication.model.expected.conditions .established .established == .established
#guard acceptApplication.model.expected.conditions .negated .established == .negated
#guard acceptApplication.model.expected.conditions .established .negated == .negated
#guard acceptApplication.model.expected.conditions .established .undetermined == .undetermined
#guard acceptApplication.model.expected.conditions .undetermined .established == .undetermined

end CnLaw.AuthorRelationExample
