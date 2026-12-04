import re
SP = '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/'
def load(src):
    if src == 'h8': return [(l.split('\t')[0], l.split('\t')[2].strip()) for l in open(SP + 'h8_nohnf11.tsv')]
    if src == 'a3': return [('a3_%d' % i, re.sub(r'\bv[1-9][0-9]*\b', 'v1', l.split('\t')[1].strip())) for i, l in enumerate(open(SP + 'a3_terms.txt')) if l.startswith('not-tower')]
    if src == 'rnd': return [(l.split('\t')[0], l.split('\t')[1].strip()) for l in open(SP + 'i9_rnd14.tsv')]
