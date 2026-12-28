-- Print the page, external file and target of each PDF remote GoTo action.
local pdf = assert(pdfe.open(arg[1]))
for page = 1, pdfe.getnofpages(pdf) do
    local annotations = pdfe.getpage(pdf, page).Annots
    if annotations then
        for i = 1, #annotations do
            local action = annotations[i].A
            if action and action.S == 'GoToR' then
                print(page, action.F, action.D)
            end
        end
    end
end
pdfe.close(pdf)
