from pathlib import Path
P = Path(__file__).resolve().parent
def tree(xs):
    if len(xs)==1: return 'leaf'
    j = len(xs)//2
    gap = xs[j] - xs[j-1]
    return '(node ' + tree(xs[:j]) + ' ' + str(gap) + ' ' + tree(xs[j:]) + ')'
def generate():
    pts = list(map(int, (P/'R.txt').read_text().split()))
    if not (pts==sorted(set(pts)) and len(pts)==6241 and pts[-1]<749040 and pts[0]==134):
        raise ValueError('Invalid relative set')
    out = ['import Gaps', '', '/- Generated from the sorted exponents in R.txt. -/',
           'namespace TMC', 'open Gaps', '', 'namespace Input', '']
    def split(xs):
        if len(xs) <= 100:
            name = 'r' + str(xs[0])
            out.append('def '+name+' : Gaps := '+tree(xs))
            return name
        j=len(xs)//2
        gap=xs[j]-xs[j-1]
        return '(node '+split(xs[:j])+' '+str(gap)+' '+split(xs[j:])+')'
    term = split(pts)
    out.extend(['','def relative : Gaps := '+term, '', 'end Input','end TMC',''])
    return '\n'.join(out)
if __name__ == '__main__':
    print(generate(),end='')

