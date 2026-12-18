import CnLaw.Semantics.Constitution.GeneralPrinciples.CultureAndHeritage

open CnLaw CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.CultureAndHeritage

private def sentences := article22.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def culture := developCulture.model.expected
#guard culture.modality == .duty
#guard culture.serviceGoals .established .established == .established
#guard culture.serviceGoals .established .undetermined == .undetermined
#guard [culture.library, culture.museum, culture.culturalCenter].eraseDups.length == 3

private def heritage := protectHeritage.model.expected.protection
#guard heritage.effect == .duty
#guard heritage.activeStatus (.established, .established, .negated, .negated) == .established
#guard heritage.activeStatus (.established, .negated, .established, .negated) == .established
#guard heritage.activeStatus (.established, .negated, .negated, .established) == .established
#guard heritage.activeStatus (.established, .negated, .negated, .undetermined) == .undetermined
#guard heritage.activeStatus (.established, .negated, .negated, .negated) == .negated

private def culturalList :=
  "文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业"

private def spansOf (row : SentenceProjection) (text : String) :=
  row.tree.constituentSpans.filter fun part =>
    ((row.source.quotation.drop part.span.1).take (part.span.2 - part.span.1)).toString == text

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  (spansOf row "为人民服务、为社会主义服务的").any (fun modifier =>
    modifier.parent.isSome && (spansOf row culturalList).any (·.parent == modifier.parent)) &&
  row.tree.subtrees.any fun part =>
    part.value.cat.review.any fun review =>
      review.scope.any fun entry => entry.1 == "句法候选（非默认）"
